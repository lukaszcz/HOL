(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtLib_GraphProof :> SmtLib_GraphProof =
struct
  open SmtLib_GraphFrontend SmtReplayGraph
  structure F = SmtLib_GraphFrontend
  structure G = SmtReplayGraph
  type versions = {requested : string, resolved : string}
  datatype 'proof packet = Packet of
    {proof : 'proof, graph : G.graph, scope : G.scope, solver : string,
     versions : versions, variables : F.solver_variable list,
     private_bindings : F.private_binding list, close : unit -> unit}
  fun new {reader : F.reader, proof, requested_version, close} =
    let
      val closed = ref false
      fun finish () = if !closed then () else (closed := true; close ())
    in Packet {proof = proof, graph = #graph reader, scope = #scope reader,
      solver = #solver reader,
      versions = {requested = requested_version, resolved = #version reader},
      variables = (#solver_variables reader) (),
      private_bindings = (#private_bindings reader) (),
      close = finish} end
  fun proof (Packet {proof, ...}) = proof
  fun graph (Packet {graph, ...}) = graph
  fun scope (Packet {scope, ...}) = scope
  fun solver (Packet {solver, ...}) = solver
  fun versions (Packet {versions, ...}) = versions
  fun variables (Packet {variables, ...}) = variables
  fun private_bindings (Packet {private_bindings, ...}) = private_bindings
  fun close (Packet {close, ...}) = close ()
end
