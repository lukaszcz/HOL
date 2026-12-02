(* SAME original Source/Work checked carrier + complete-beta substage.
   All preprocessing/default/query-parity and global/private costs stay open. *)
structure SmtLib_OwnedCarrierSourceStage :> SmtLib_OwnedCarrierSourceStage =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure T = SmtLib_OwnedCarrierTraversal
  structure F = SmtLib_GraphSourcePortfolio
  structure GP = SmtLib_GraphPreprocess
  val _ = SmtLib_OwnedCarrierTraversal.source_conversion
  val _ = SmtLib_GraphSourcePortfolio.binder_transport
  val _ = SmtLib_GraphPreprocess.from_portfolio
  val ERR = Feedback.mk_HOL_ERR "SmtLib_OwnedCarrierSourceStage"
  type row = {occurrence : int,index : int,view : G.source}
  datatype owner = Owner of
    {graph : G.graph,sources : S.sources,work : W.portfolio,
     limits : W.limits,traversal : T.owner,rows : row list}
  fun close (Owner {work,traversal,...}) = (T.close traversal;W.close work)
  fun protected owner action = action () handle primary =>
    (close owner;raise primary)
  fun meta (owner as Owner {work,...}) action =
    protected owner (fn () => W.with_step work action)
  fun begin work {views,check_type,scope_opened} =
    let
      val sources = W.original_sources work
      fun prepare () = W.with_step work (fn () =>
        let
          val originals = S.reconciliation_sources sources
          fun count [] n = n
            | count (_::rest) n = (W.spend work 1;count rest (n+1))
          val total = count originals 0
          val _ = if total > 0 then () else
            raise ERR "begin" "original denial missing"
          fun rows [] [] _ = []
            | rows (_::rest)
                ((view : G.source)::more) occurrence =
              let (* Exactly the retained row and list incidence; private
                     getters/constructor work is not a global cost receipt. *)
                  val _ = W.spend work 2
                  val index = if occurrence = 0 then total-1 else occurrence-1
              in {occurrence = occurrence,index = index,view = view} ::
                 rows rest more (occurrence+1) end
            | rows _ _ _ = raise ERR "begin" "exact Source view count differs"
        in rows originals views 0 end)
      val rows = prepare () handle primary => (W.close work;raise primary)
      val traversal = T.begin work {check_type = check_type,
        scope_opened = scope_opened}
    in Owner {graph = S.owning_graph sources,sources = sources,work = work,
        limits = W.semantic_limits work,traversal = traversal,rows = rows}
    end
  fun build (owner as Owner {graph,sources,work,limits,traversal,rows}) =
    protected owner (fn () =>
      let
        fun original ({index,...} : row) = meta owner (fn () =>
          (W.spend work 1;F.original sources index))
        fun process (row as {occurrence,view,...} : row) =
          let val fact = original row
          in case T.run_owned traversal {occurrence = occurrence,view = view}
             of NONE => fact
              | SOME converted =>
                let val plan = T.source_conversion traversal converted
                in meta owner (fn () =>
                  (W.spend work 1;F.binder_transport plan fact)) end
          end
        val (first,rest) = case rows of denied::assumptions =>
            (process denied,List.map process assumptions)
          | [] => raise ERR "build" "original denial missing"
        (* No new negation, raw import or arbitrary goal override: the query
           goal is the existing child of the processed original negation.
           Initial denial retains its original input-cap policy unchanged. *)
        val goal = meta owner (fn () =>
          (W.spend work 1;
           case G.view graph (F.endpoint first) of
             G.Application (_,body) => body
           | _ => raise ERR "build" "processed denial not negation"))
      in meta owner (fn () =>
           GP.from_portfolio (F.validate graph sources
             {assumptions = rest,goal = goal,denied = first,
              template_limit = #template_limit limits}))
      end)
end
