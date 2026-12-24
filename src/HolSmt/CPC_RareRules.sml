(*
  Generated file: do not edit.  Regenerate it in the holsmt-validation
  repository with

    python3 tools/gen_cvc5_rare_rules.py --hol-root DIR

  from cvc5 commit
  f3b21c4483d3b88dc63cb7cd3e5eb092eee5e341,
  file proofs/eo/cpc/rules/Rewrites.eo.

  The rules below are part of cvc5:

  cvc5 is copyright (C) 2009-2026 by its authors and contributors (see the file
  AUTHORS) and their institutional affiliations.  All rights reserved.

  Redistribution and use in source and binary forms, with or without
  modification, are permitted provided that the following conditions are
  met:

  1. Redistributions of source code must retain the above copyright
     notice, this list of conditions and the following disclaimer.

  2. Redistributions in binary form must reproduce the above copyright
     notice, this list of conditions and the following disclaimer in the
     documentation and/or other materials provided with the distribution.

  3. Neither the name of the copyright holder nor the names of its
     contributors may be used to endorse or promote products derived from
     this software without specific prior written permission.

  THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT OWNERS AND CONTRIBUTORS
  ''AS IS'' AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
  LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
  A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
  OWNERS OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
  SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
  LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
  DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
  THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
  (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
  OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
*)

structure CPC_RareRules =
struct

  (* args: the patterns of cvc5's :args, each with its :list flag.
     Terms are cvc5's text. *)
  type rule =
    {name : string, args : (string * bool) list, conclusion : string}

  val rules : rule list = [
    {name = "arith-div-total-zero-real",
     args = [("t1", false)],
     conclusion = "(= (/_total t1 0/1) 0/1)"},
    {name = "arith-div-total-zero-int",
     args = [("t1", false)],
     conclusion = "(= (/_total t1 0) 0/1)"},
    {name = "arith-int-div-total",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (div t1 s1) (div_total t1 s1))"},
    {name = "arith-int-div-total-one",
     args = [("t1", false)],
     conclusion = "(= (div_total t1 1) t1)"},
    {name = "arith-int-div-total-zero",
     args = [("t1", false)],
     conclusion = "(= (div_total t1 0) 0)"},
    {name = "arith-int-div-total-neg",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (div_total t1 s1) (- (div_total t1 (- s1))))"},
    {name = "arith-int-mod-total",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (mod t1 s1) (mod_total t1 s1))"},
    {name = "arith-int-mod-total-one",
     args = [("t1", false)],
     conclusion = "(= (mod_total t1 1) 0)"},
    {name = "arith-int-mod-total-zero",
     args = [("t1", false)],
     conclusion = "(= (mod_total t1 0) t1)"},
    {name = "arith-int-mod-total-neg",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (mod_total t1 s1) (mod_total t1 (- s1)))"},
    {name = "arith-elim-gt",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (> t1 s1) (not (>= s1 t1)))"},
    {name = "arith-elim-lt",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (< t1 s1) (not (>= t1 s1)))"},
    {name = "arith-elim-int-gt",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (> t1 s1) (>= t1 (+ s1 1)))"},
    {name = "arith-elim-int-lt",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (< t1 s1) (>= s1 (+ t1 1)))"},
    {name = "arith-elim-leq",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (<= t1 s1) (>= s1 t1))"},
    {name = "arith-leq-norm",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (<= t1 s1) (not (>= t1 (+ s1 1))))"},
    {name = "arith-geq-tighten",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (not (>= t1 s1)) (>= s1 (+ t1 1)))"},
    {name = "arith-geq-norm1-int",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (>= t1 s1) (>= (- t1 s1) 0))"},
    {name = "arith-geq-norm1-real",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (>= t1 s1) (>= (- t1 s1) 0/1))"},
    {name = "arith-eq-elim-real",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (= t1 s1) (and (>= t1 s1) (<= t1 s1)))"},
    {name = "arith-eq-elim-int",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (= t1 s1) (and (>= t1 s1) (<= t1 s1)))"},
    {name = "arith-to-int-elim-to-real",
     args = [("x1", false)],
     conclusion = "(= (to_int (to_real x1)) x1)"},
    {name = "arith-mod-over-mod-1",
     args = [("c1", false), ("r1", false)],
     conclusion = "(= (mod_total (mod_total r1 c1) c1) (mod_total r1 c1))"},
    {name = "arith-mod-over-mod",
     args = [("c1", false), ("ts1", true), ("r1", false), ("ss1", true)],
     conclusion =
       "(= (mod_total (+ ts1 (mod_total r1 c1) ss1) c1) (mod_total \
       \(eo::list_singleton_elim + (+ ts1 r1 ss1)) c1))"},
    {name = "arith-mod-over-mod-mult",
     args = [("c1", false), ("ts1", true), ("r1", false), ("ss1", true)],
     conclusion =
       "(= (mod_total (* ts1 (mod_total r1 c1) ss1) c1) (mod_total \
       \(eo::list_singleton_elim * (* ts1 r1 ss1)) c1))"},
    {name = "arith-int-eq-conflict",
     args = [("t1", false), ("c1", false)],
     conclusion = "(= (= (to_real t1) c1) false)"},
    {name = "arith-int-geq-tighten",
     args = [("t1", false), ("c1", false), ("cc1", false)],
     conclusion = "(= (>= (to_real t1) c1) (>= t1 cc1))"},
    {name = "arith-divisible-elim",
     args = [("n1", false), ("t1", false)],
     conclusion = "(= (divisible n1 t1) (= (mod_total t1 n1) 0))"},
    {name = "arith-abs-eq",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (= (abs x1) (abs y1)) (or (= x1 y1) (= x1 (- y1))))"},
    {name = "arith-abs-int-gt",
     args = [("x1", false), ("y1", false)],
     conclusion =
       "(= (> (abs x1) (abs y1)) (eo::define ((_let_1 (- y1))) (eo::define \
       \((_let_2 (- x1))) (eo::define ((_let_3 (>= y1 0))) (ite (>= x1 0) \
       \(ite _let_3 (> x1 y1) (> x1 _let_1)) (ite _let_3 (> _let_2 y1) (> \
       \_let_2 _let_1)))))))"},
    {name = "arith-abs-real-gt",
     args = [("x1", false), ("y1", false)],
     conclusion =
       "(= (> (abs x1) (abs y1)) (eo::define ((_let_1 (- y1))) (eo::define \
       \((_let_2 (- x1))) (eo::define ((_let_3 (>= y1 0/1))) (ite (>= x1 0/1) \
       \(ite _let_3 (> x1 y1) (> x1 _let_1)) (ite _let_3 (> _let_2 y1) (> \
       \_let_2 _let_1)))))))"},
    {name = "arith-geq-ite-lift",
     args = [("C1", false), ("t1", false), ("s1", false), ("r1", false)],
     conclusion = "(= (>= (ite C1 t1 s1) r1) (ite C1 (>= t1 r1) (>= s1 r1)))"},
    {name = "arith-leq-ite-lift",
     args = [("C1", false), ("t1", false), ("s1", false), ("r1", false)],
     conclusion = "(= (<= (ite C1 t1 s1) r1) (ite C1 (<= t1 r1) (<= s1 r1)))"},
    {name = "arith-min-lt1",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (<= (ite (< t1 s1) t1 s1) t1) true)"},
    {name = "arith-min-lt2",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (<= (ite (< t1 s1) t1 s1) s1) true)"},
    {name = "arith-max-geq1",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (>= (ite (>= t1 s1) t1 s1) t1) true)"},
    {name = "arith-max-geq2",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (>= (ite (>= t1 s1) t1 s1) s1) true)"},
    {name = "array-read-over-write",
     args = [("t1", false), ("i1", false), ("e1", false)],
     conclusion = "(= (select (store t1 i1 e1) i1) e1)"},
    {name = "array-read-over-write2",
     args = [("t1", false), ("i1", false), ("j1", false), ("e1", false)],
     conclusion = "(= (select (store t1 i1 e1) j1) (select t1 j1))"},
    {name = "array-store-overwrite",
     args = [("t1", false), ("i1", false), ("e1", false), ("f1", false)],
     conclusion = "(= (store (store t1 i1 e1) i1 f1) (store t1 i1 f1))"},
    {name = "array-store-self",
     args = [("t1", false), ("i1", false)],
     conclusion = "(= (store t1 i1 (select t1 i1)) t1)"},
    {name = "array-read-over-write-split",
     args = [("t1", false), ("i1", false), ("e1", false), ("j1", false)],
     conclusion =
       "(= (select (store t1 j1 e1) i1) (ite (= i1 j1) e1 (select t1 i1)))"},
    {name = "array-store-swap",
     args = [("t1", false), ("i1", false), ("j1", false), ("e1", false),
       ("f1", false)],
     conclusion =
       "(= (store (store t1 i1 e1) j1 f1) (store (store t1 j1 f1) i1 e1))"},
    {name = "bool-double-not-elim",
     args = [("t1", false)],
     conclusion = "(= (not (not t1)) t1)"},
    {name = "bool-not-true",
     args = [("t1", false)],
     conclusion = "(= (not t1) true)"},
    {name = "bool-not-false",
     args = [("t1", false)],
     conclusion = "(= (not t1) false)"},
    {name = "bool-eq-true",
     args = [("t1", false)],
     conclusion = "(= (= t1 true) t1)"},
    {name = "bool-eq-false",
     args = [("t1", false)],
     conclusion = "(= (= t1 false) (not t1))"},
    {name = "bool-eq-nrefl",
     args = [("x1", false)],
     conclusion = "(= (= x1 (not x1)) false)"},
    {name = "bool-impl-false1",
     args = [("t1", false)],
     conclusion = "(= (=> t1 false) (not t1))"},
    {name = "bool-impl-false2",
     args = [("t1", false)],
     conclusion = "(= (=> false t1) true)"},
    {name = "bool-impl-true1",
     args = [("t1", false)],
     conclusion = "(= (=> t1 true) true)"},
    {name = "bool-impl-true2",
     args = [("t1", false)],
     conclusion = "(= (=> true t1) t1)"},
    {name = "bool-impl-elim",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (=> t1 s1) (or (not t1) s1))"},
    {name = "bool-dual-impl-eq",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (and (=> t1 s1) (=> s1 t1)) (= t1 s1))"},
    {name = "bool-and-conf",
     args = [("xs1", true), ("w1", false), ("ys1", true), ("zs1", true)],
     conclusion = "(= (and xs1 w1 ys1 (not w1) zs1) false)"},
    {name = "bool-and-conf2",
     args = [("xs1", true), ("w1", false), ("ys1", true), ("zs1", true)],
     conclusion = "(= (and xs1 (not w1) ys1 w1 zs1) false)"},
    {name = "bool-or-taut",
     args = [("xs1", true), ("w1", false), ("ys1", true), ("zs1", true)],
     conclusion = "(= (or xs1 w1 ys1 (not w1) zs1) true)"},
    {name = "bool-or-taut2",
     args = [("xs1", true), ("w1", false), ("ys1", true), ("zs1", true)],
     conclusion = "(= (or xs1 (not w1) ys1 w1 zs1) true)"},
    {name = "bool-or-de-morgan",
     args = [("x1", false), ("y1", false), ("zs1", true)],
     conclusion =
       "(= (not (or x1 y1 zs1)) (and (not x1) (not (eo::list_singleton_elim \
       \or (or y1 zs1)))))"},
    {name = "bool-implies-de-morgan",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (not (=> x1 y1)) (and x1 (not y1)))"},
    {name = "bool-and-de-morgan",
     args = [("x1", false), ("y1", false), ("zs1", true)],
     conclusion =
       "(= (not (and x1 y1 zs1)) (or (not x1) (not (eo::list_singleton_elim \
       \and (and y1 zs1)))))"},
    {name = "bool-or-and-distrib",
     args = [("y1", false), ("y2", false), ("ys1", true), ("z1", false),
       ("zs1", true)],
     conclusion =
       "(= (or (and y1 y2 ys1) z1 zs1) (and (or y1 z1 zs1) (or \
       \(eo::list_singleton_elim and (and y2 ys1)) z1 zs1)))"},
    {name = "bool-implies-or-distrib",
     args = [("y1", false), ("y2", false), ("ys1", true), ("z1", false)],
     conclusion =
       "(= (=> (or y1 y2 ys1) z1) (and (=> y1 z1) (=> \
       \(eo::list_singleton_elim or (or y2 ys1)) z1)))"},
    {name = "bool-xor-refl",
     args = [("x1", false)],
     conclusion = "(= (xor x1 x1) false)"},
    {name = "bool-xor-nrefl",
     args = [("x1", false)],
     conclusion = "(= (xor x1 (not x1)) true)"},
    {name = "bool-xor-false",
     args = [("x1", false)],
     conclusion = "(= (xor x1 false) x1)"},
    {name = "bool-xor-true",
     args = [("x1", false)],
     conclusion = "(= (xor x1 true) (not x1))"},
    {name = "bool-xor-comm",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (xor x1 y1) (xor y1 x1))"},
    {name = "bool-xor-elim",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (xor x1 y1) (= (not x1) y1))"},
    {name = "bool-not-xor-elim",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (not (xor x1 y1)) (= x1 y1))"},
    {name = "bool-not-eq-elim1",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (not (= x1 y1)) (= (not x1) y1))"},
    {name = "bool-not-eq-elim2",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (not (= x1 y1)) (= x1 (not y1)))"},
    {name = "ite-neg-branch",
     args = [("c1", false), ("x1", false), ("y1", false)],
     conclusion = "(= (ite c1 x1 y1) (= c1 x1))"},
    {name = "ite-then-true",
     args = [("c1", false), ("x1", false)],
     conclusion = "(= (ite c1 true x1) (or c1 x1))"},
    {name = "ite-else-false",
     args = [("c1", false), ("x1", false)],
     conclusion = "(= (ite c1 x1 false) (and c1 x1))"},
    {name = "ite-then-false",
     args = [("c1", false), ("x1", false)],
     conclusion = "(= (ite c1 false x1) (and (not c1) x1))"},
    {name = "ite-else-true",
     args = [("c1", false), ("x1", false)],
     conclusion = "(= (ite c1 x1 true) (or (not c1) x1))"},
    {name = "ite-then-lookahead-self",
     args = [("c1", false), ("x1", false)],
     conclusion = "(= (ite c1 c1 x1) (ite c1 true x1))"},
    {name = "ite-else-lookahead-self",
     args = [("c1", false), ("x1", false)],
     conclusion = "(= (ite c1 x1 c1) (ite c1 x1 false))"},
    {name = "ite-then-lookahead-not-self",
     args = [("c1", false), ("x1", false)],
     conclusion = "(= (ite c1 (not c1) x1) (ite c1 false x1))"},
    {name = "ite-else-lookahead-not-self",
     args = [("c1", false), ("x1", false)],
     conclusion = "(= (ite c1 x1 (not c1)) (ite c1 x1 true))"},
    {name = "ite-expand",
     args = [("c1", false), ("x1", false), ("y1", false)],
     conclusion = "(= (ite c1 x1 y1) (and (or (not c1) x1) (or c1 y1)))"},
    {name = "bool-not-ite-elim",
     args = [("c1", false), ("x1", false), ("y1", false)],
     conclusion = "(= (not (ite c1 x1 y1)) (ite c1 (not x1) (not y1)))"},
    {name = "ite-true-cond",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (ite true x1 y1) x1)"},
    {name = "ite-false-cond",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (ite false x1 y1) y1)"},
    {name = "ite-not-cond",
     args = [("c1", false), ("x1", false), ("y1", false)],
     conclusion = "(= (ite (not c1) x1 y1) (ite c1 y1 x1))"},
    {name = "ite-eq-branch",
     args = [("c1", false), ("x1", false)],
     conclusion = "(= (ite c1 x1 x1) x1)"},
    {name = "ite-then-lookahead",
     args = [("c1", false), ("x1", false), ("y1", false), ("z1", false)],
     conclusion = "(= (ite c1 (ite c1 x1 y1) z1) (ite c1 x1 z1))"},
    {name = "ite-else-lookahead",
     args = [("c1", false), ("x1", false), ("y1", false), ("z1", false)],
     conclusion = "(= (ite c1 x1 (ite c1 y1 z1)) (ite c1 x1 z1))"},
    {name = "ite-then-neg-lookahead",
     args = [("c1", false), ("x1", false), ("y1", false), ("z1", false)],
     conclusion = "(= (ite c1 (ite (not c1) x1 y1) z1) (ite c1 y1 z1))"},
    {name = "ite-else-neg-lookahead",
     args = [("c1", false), ("x1", false), ("y1", false), ("z1", false)],
     conclusion = "(= (ite c1 x1 (ite (not c1) y1 z1)) (ite c1 x1 y1))"},
    {name = "bv-concat-extract-merge",
     args = [("xs1", true), ("s1", false), ("ys1", true), ("i1", false),
       ("j1", false), ("j2", false), ("k1", false)],
     conclusion =
       "(= (concat xs1 (extract k1 j2 s1) (extract j1 i1 s1) ys1) \
       \(eo::list_singleton_elim concat (concat xs1 (extract k1 i1 s1) \
       \ys1)))"},
    {name = "bv-extract-extract",
     args = [("x1", false), ("i1", false), ("j1", false), ("k1", false),
       ("l1", false), ("ll1", false), ("kk1", false)],
     conclusion =
       "(= (extract l1 k1 (extract j1 i1 x1)) (extract ll1 kk1 x1))"},
    {name = "bv-extract-whole",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (extract n1 0 x1) x1)"},
    {name = "bv-extract-concat-1",
     args = [("x1", false), ("xs1", true), ("y1", false), ("i1", false),
       ("j1", false)],
     conclusion = "(= (extract j1 i1 (concat xs1 y1 x1)) (extract j1 i1 x1))"},
    {name = "bv-extract-concat-2",
     args = [("x1", false), ("xs1", true), ("y1", false), ("i1", false),
       ("j1", false), ("u1", false), ("u2", false)],
     conclusion =
       "(= (extract j1 i1 (concat xs1 y1 x1)) (concat (extract u1 0 \
       \(eo::list_singleton_elim concat (concat xs1 y1))) (extract u2 i1 \
       \x1)))"},
    {name = "bv-extract-concat-3",
     args = [("x1", false), ("y1", false), ("xs1", true), ("i1", false),
       ("j1", false), ("u1", false), ("l1", false)],
     conclusion =
       "(= (extract j1 i1 (concat xs1 y1 x1)) (extract u1 l1 \
       \(eo::list_singleton_elim concat (concat xs1 y1))))"},
    {name = "bv-extract-concat-4",
     args = [("x1", false), ("y1", false), ("xs1", true), ("i1", false),
       ("j1", false)],
     conclusion =
       "(= (extract j1 i1 (concat x1 xs1 y1)) (extract j1 i1 \
       \(eo::list_singleton_elim concat (concat xs1 y1))))"},
    {name = "bv-eq-extract-elim1",
     args = [("x1", false), ("y1", false), ("i1", false), ("j1", false),
       ("wm1", false), ("jp1", false), ("im1", false)],
     conclusion =
       "(= (= (extract j1 i1 x1) y1) (= x1 (concat (extract wm1 jp1 x1) y1 \
       \(extract im1 0 x1))))"},
    {name = "bv-eq-extract-elim2",
     args = [("x1", false), ("y1", false), ("j1", false), ("wm1", false),
       ("jp1", false)],
     conclusion =
       "(= (= (extract j1 0 x1) y1) (= x1 (concat (extract wm1 jp1 x1) y1)))"},
    {name = "bv-eq-extract-elim3",
     args = [("x1", false), ("y1", false), ("i1", false), ("j1", false),
       ("im1", false)],
     conclusion =
       "(= (= (extract j1 i1 x1) y1) (= x1 (concat y1 (extract im1 0 x1))))"},
    {name = "bv-extract-not",
     args = [("x1", false), ("i1", false), ("j1", false)],
     conclusion = "(= (extract j1 i1 (bvnot x1)) (bvnot (extract j1 i1 x1)))"},
    {name = "bv-extract-sign-extend-1",
     args = [("x1", false), ("low1", false), ("high1", false), ("k1", false)],
     conclusion =
       "(= (extract high1 low1 (sign_extend k1 x1)) (extract high1 low1 x1))"},
    {name = "bv-extract-sign-extend-2",
     args = [("x1", false), ("low1", false), ("high1", false), ("k1", false),
       ("nm1", false), ("sn1", false)],
     conclusion =
       "(= (extract high1 low1 (sign_extend k1 x1)) (sign_extend sn1 (extract \
       \nm1 low1 x1)))"},
    {name = "bv-extract-sign-extend-3",
     args = [("x1", false), ("low1", false), ("high1", false), ("k1", false),
       ("rn1", false), ("nm1", false)],
     conclusion =
       "(= (extract high1 low1 (sign_extend k1 x1)) (repeat rn1 (extract nm1 \
       \nm1 x1)))"},
    {name = "bv-not-xor",
     args = [("x1", false), ("x2", false), ("xs1", true)],
     conclusion = "(= (bvnot (bvxor x1 x2 xs1)) (bvxor (bvnot x1) x2 xs1))"},
    {name = "bv-and-simplify-1",
     args = [("xs1", true), ("ys1", true), ("zs1", true), ("x1", false),
       ("w1", false)],
     conclusion = "(= (bvand xs1 (bvnot x1) ys1 x1 zs1) (@bv 0 w1))"},
    {name = "bv-and-simplify-2",
     args = [("xs1", true), ("ys1", true), ("zs1", true), ("x1", false),
       ("w1", false)],
     conclusion = "(= (bvand xs1 x1 ys1 (bvnot x1) zs1) (@bv 0 w1))"},
    {name = "bv-or-simplify-1",
     args = [("xs1", true), ("ys1", true), ("zs1", true), ("x1", false),
       ("w1", false)],
     conclusion = "(= (bvor xs1 (bvnot x1) ys1 x1 zs1) (bvnot (@bv 0 w1)))"},
    {name = "bv-or-simplify-2",
     args = [("xs1", true), ("ys1", true), ("zs1", true), ("x1", false),
       ("w1", false)],
     conclusion = "(= (bvor xs1 x1 ys1 (bvnot x1) zs1) (bvnot (@bv 0 w1)))"},
    {name = "bv-xor-simplify-1",
     args = [("xs1", true), ("ys1", true), ("zs1", true), ("x1", false)],
     conclusion =
       "(= (bvxor xs1 x1 ys1 x1 zs1) (eo::list_singleton_elim bvxor (bvxor \
       \xs1 ys1 zs1)))"},
    {name = "bv-xor-simplify-2",
     args = [("xs1", true), ("ys1", true), ("zs1", true), ("x1", false)],
     conclusion =
       "(= (bvxor xs1 x1 ys1 (bvnot x1) zs1) (bvnot (eo::list_singleton_elim \
       \bvxor (bvxor xs1 ys1 zs1))))"},
    {name = "bv-xor-simplify-3",
     args = [("xs1", true), ("ys1", true), ("zs1", true), ("x1", false)],
     conclusion =
       "(= (bvxor xs1 (bvnot x1) ys1 x1 zs1) (bvnot (eo::list_singleton_elim \
       \bvxor (bvxor xs1 ys1 zs1))))"},
    {name = "bv-ult-add-one",
     args = [("x1", false), ("ys1", true), ("zs1", true), ("c1", false),
       ("w1", false)],
     conclusion =
       "(= (bvult x1 (bvadd ys1 c1 zs1)) (eo::define ((_let_1 \
       \(eo::list_singleton_elim bvadd (bvadd ys1 zs1)))) (and (not (= _let_1 \
       \(bvnot (@bv 0 w1)))) (not (bvult _let_1 x1)))))"},
    {name = "bv-mult-slt-mult-1",
     args = [("x1", false), ("y1", false), ("a1", false), ("n1", false),
       ("m1", false), ("tn1", false), ("an1", false)],
     conclusion =
       "(= (eo::define ((_let_1 (sign_extend m1 a1))) (bvslt (bvmul \
       \(sign_extend n1 y1) _let_1) (bvmul (sign_extend n1 x1) _let_1))) \
       \(eo::define ((_let_1 (@bv 0 an1))) (and (not (= (bvsub y1 x1) (@bv 0 \
       \tn1))) (not (= a1 _let_1)) (= (bvslt y1 x1) (bvsgt a1 _let_1)))))"},
    {name = "bv-mult-slt-mult-2",
     args = [("x1", false), ("y1", false), ("a1", false), ("n1", false),
       ("m1", false), ("tn1", false), ("an1", false)],
     conclusion =
       "(= (eo::define ((_let_1 (sign_extend m1 a1))) (bvslt (bvmul \
       \(zero_extend n1 y1) _let_1) (bvmul (zero_extend n1 x1) _let_1))) \
       \(eo::define ((_let_1 (@bv 0 an1))) (and (not (= (bvsub y1 x1) (@bv 0 \
       \tn1))) (not (= a1 _let_1)) (= (bvult y1 x1) (bvsgt a1 _let_1)))))"},
    {name = "bv-commutative-xor",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvxor x1 y1) (bvxor y1 x1))"},
    {name = "bv-commutative-comp",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvcomp x1 y1) (bvcomp y1 x1))"},
    {name = "bv-zero-extend-eliminate-0",
     args = [("x1", false)],
     conclusion = "(= (zero_extend 0 x1) x1)"},
    {name = "bv-sign-extend-eliminate-0",
     args = [("x1", false)],
     conclusion = "(= (sign_extend 0 x1) x1)"},
    {name = "bv-not-neq",
     args = [("x1", false)],
     conclusion = "(= (= x1 (bvnot x1)) false)"},
    {name = "bv-ult-ones",
     args = [("x1", false), ("n1", false), ("w1", false)],
     conclusion = "(= (bvult x1 (@bv n1 w1)) (distinct x1 (@bv n1 w1)))"},
    {name = "bv-concat-merge-const",
     args = [("xs1", true), ("n1", false), ("w1", false), ("n2", false),
       ("w2", false), ("ww1", false), ("zs1", true)],
     conclusion =
       "(= (concat xs1 (@bv n1 w1) (@bv n2 w2) zs1) (eo::define ((_let_1 \
       \(int.pow2 w2))) (eo::list_singleton_elim concat (concat xs1 (@bv (+ \
       \(* n1 _let_1) (mod n2 _let_1)) ww1) zs1))))"},
    {name = "bv-commutative-add",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvadd x1 y1) (bvadd y1 x1))"},
    {name = "bv-sub-eliminate",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvsub x1 y1) (bvadd x1 (bvneg y1)))"},
    {name = "bv-ite-width-one",
     args = [("x1", false)],
     conclusion =
       "(= (eo::define ((_let_1 (@bv 1 1))) (ite (= x1 _let_1) _let_1 (@bv 0 \
       \1))) x1)"},
    {name = "bv-ite-width-one-not",
     args = [("x1", false)],
     conclusion =
       "(= (eo::define ((_let_1 (@bv 0 1))) (ite (= x1 _let_1) (@bv 1 1) \
       \_let_1)) (bvnot x1))"},
    {name = "bv-eq-xor-solve",
     args = [("x1", false), ("y1", false), ("z1", false)],
     conclusion = "(= (= (= (bvxor x1 y1) z1) (= x1 (bvxor z1 y1))) true)"},
    {name = "bv-eq-not-solve",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (= (= (bvnot x1) y1) (= x1 (bvnot y1))) true)"},
    {name = "bv-ugt-eliminate",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvugt x1 y1) (bvult y1 x1))"},
    {name = "bv-uge-eliminate",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvuge x1 y1) (bvule y1 x1))"},
    {name = "bv-sgt-eliminate",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvsgt x1 y1) (bvslt y1 x1))"},
    {name = "bv-sge-eliminate",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvsge x1 y1) (bvsle y1 x1))"},
    {name = "bv-sle-eliminate",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvsle x1 y1) (not (bvslt y1 x1)))"},
    {name = "bv-redor-eliminate",
     args = [("x1", false), ("w1", false)],
     conclusion = "(= (bvredor x1) (bvnot (bvcomp x1 (@bv 0 w1))))"},
    {name = "bv-redand-eliminate",
     args = [("x1", false), ("w1", false)],
     conclusion = "(= (bvredand x1) (bvcomp x1 (bvnot (@bv 0 w1))))"},
    {name = "bv-ule-eliminate",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvule x1 y1) (not (bvult y1 x1)))"},
    {name = "bv-comp-eliminate",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvcomp x1 y1) (ite (= x1 y1) (@bv 1 1) (@bv 0 1)))"},
    {name = "bv-rotate-left-eliminate-1",
     args = [("x1", false), ("amount1", false), ("u1", false), ("u2", false),
       ("l1", false)],
     conclusion =
       "(= (rotate_left amount1 x1) (concat (extract u1 0 x1) (extract u2 l1 \
       \x1)))"},
    {name = "bv-rotate-left-eliminate-2",
     args = [("x1", false), ("amount1", false)],
     conclusion = "(= (rotate_left amount1 x1) x1)"},
    {name = "bv-rotate-right-eliminate-1",
     args = [("x1", false), ("amount1", false), ("u1", false), ("u2", false),
       ("l1", false)],
     conclusion =
       "(= (rotate_right amount1 x1) (concat (extract u1 0 x1) (extract u2 l1 \
       \x1)))"},
    {name = "bv-rotate-right-eliminate-2",
     args = [("x1", false), ("amount1", false)],
     conclusion = "(= (rotate_right amount1 x1) x1)"},
    {name = "bv-nand-eliminate",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvnand x1 y1) (bvnot (bvand x1 y1)))"},
    {name = "bv-nor-eliminate",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvnor x1 y1) (bvnot (bvor x1 y1)))"},
    {name = "bv-xnor-eliminate",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvxnor x1 y1) (bvnot (bvxor x1 y1)))"},
    {name = "bv-sdiv-eliminate",
     args = [("x1", false), ("y1", false), ("nm1", false)],
     conclusion =
       "(= (bvsdiv x1 y1) (eo::define ((_let_1 (@bv 1 1))) (eo::define \
       \((_let_2 (= (extract nm1 nm1 y1) _let_1))) (eo::define ((_let_3 (= \
       \(extract nm1 nm1 x1) _let_1))) (eo::define ((_let_4 (bvudiv (ite \
       \_let_3 (bvneg x1) x1) (ite _let_2 (bvneg y1) y1)))) (ite (xor _let_3 \
       \_let_2) (bvneg _let_4) _let_4))))))"},
    {name = "bv-zero-extend-eliminate",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (zero_extend n1 x1) (concat (@bv 0 n1) x1))"},
    {name = "bv-uaddo-eliminate",
     args = [("x1", false), ("y1", false), ("w1", false)],
     conclusion =
       "(= (bvuaddo x1 y1) (eo::define ((_let_1 (@bv 0 1))) (= (extract w1 w1 \
       \(bvadd (concat _let_1 x1) (concat _let_1 y1))) (@bv 1 1))))"},
    {name = "bv-saddo-eliminate",
     args = [("x1", false), ("y1", false), ("wm1", false)],
     conclusion =
       "(= (bvsaddo x1 y1) (eo::define ((_let_1 (@bv 1 1))) (eo::define \
       \((_let_2 (extract wm1 wm1 (bvadd x1 y1)))) (eo::define ((_let_3 (@bv \
       \0 1))) (eo::define ((_let_4 (extract wm1 wm1 y1))) (eo::define \
       \((_let_5 (extract wm1 wm1 x1))) (or (and (and (= _let_5 _let_1) (= \
       \_let_4 _let_1)) (= _let_2 _let_3)) (and (and (= _let_5 _let_3) (= \
       \_let_4 _let_3)) (= _let_2 _let_1)))))))))"},
    {name = "bv-sdivo-eliminate",
     args = [("x1", false), ("y1", false), ("w1", false), ("wm1", false)],
     conclusion =
       "(= (bvsdivo x1 y1) (and (= x1 (concat (@bv 1 1) (@bv 0 wm1))) (= y1 \
       \(bvnot (@bv 0 w1)))))"},
    {name = "bv-smod-eliminate",
     args = [("x1", false), ("y1", false), ("w1", false), ("wm1", false)],
     conclusion =
       "(= (bvsmod x1 y1) (eo::define ((_let_1 (@bv 0 1))) (eo::define \
       \((_let_2 (extract wm1 wm1 y1))) (eo::define ((_let_3 (= _let_2 \
       \_let_1))) (eo::define ((_let_4 (extract wm1 wm1 x1))) (eo::define \
       \((_let_5 (= _let_4 _let_1))) (eo::define ((_let_6 (bvurem (ite _let_5 \
       \x1 (bvneg x1)) (ite _let_3 y1 (bvneg y1))))) (eo::define ((_let_7 \
       \(bvneg _let_6))) (eo::define ((_let_8 (@bv 1 1))) (ite (= _let_6 (@bv \
       \0 w1)) _let_6 (ite (and _let_5 _let_3) _let_6 (ite (and (= _let_4 \
       \_let_8) _let_3) (bvadd _let_7 y1) (ite (and _let_5 (= _let_2 _let_8)) \
       \(bvadd _let_6 y1) _let_7)))))))))))))"},
    {name = "bv-srem-eliminate",
     args = [("x1", false), ("y1", false), ("nm1", false)],
     conclusion =
       "(= (bvsrem x1 y1) (eo::define ((_let_1 (@bv 1 1))) (eo::define \
       \((_let_2 (= (extract nm1 nm1 x1) _let_1))) (eo::define ((_let_3 \
       \(bvurem (ite _let_2 (bvneg x1) x1) (ite (= (extract nm1 nm1 y1) \
       \_let_1) (bvneg y1) y1)))) (ite _let_2 (bvneg _let_3) _let_3)))))"},
    {name = "bv-usubo-eliminate",
     args = [("x1", false), ("y1", false), ("n1", false)],
     conclusion =
       "(= (bvusubo x1 y1) (= (extract n1 n1 (bvsub (zero_extend 1 x1) \
       \(zero_extend 1 y1))) (@bv 1 1)))"},
    {name = "bv-ssubo-eliminate",
     args = [("x1", false), ("y1", false), ("nm1", false)],
     conclusion =
       "(= (bvssubo x1 y1) (eo::define ((_let_1 (@bv 1 1))) (eo::define \
       \((_let_2 (extract nm1 nm1 (bvsub x1 y1)))) (eo::define ((_let_3 \
       \(extract nm1 nm1 y1))) (eo::define ((_let_4 (@bv 0 1))) (eo::define \
       \((_let_5 (extract nm1 nm1 x1))) (or (and (and (= _let_5 _let_1) (= \
       \_let_3 _let_4)) (= _let_2 _let_4)) (and (and (= _let_5 _let_4) (= \
       \_let_3 _let_1)) (= _let_2 _let_1)))))))))"},
    {name = "bv-nego-eliminate",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (bvnego x1) (= x1 (concat (@bv 1 1) (@bv 0 n1))))"},
    {name = "bv-ite-equal-children",
     args = [("c1", false), ("x1", false)],
     conclusion = "(= (bvite c1 x1 x1) x1)"},
    {name = "bv-ite-const-children-1",
     args = [("c1", false)],
     conclusion = "(= (bvite c1 (@bv 0 1) (@bv 1 1)) (bvnot c1))"},
    {name = "bv-ite-const-children-2",
     args = [("c1", false)],
     conclusion = "(= (bvite c1 (@bv 1 1) (@bv 0 1)) c1)"},
    {name = "bv-ite-equal-cond-1",
     args = [("c1", false), ("t1", false), ("e1", false), ("e2", false)],
     conclusion = "(= (bvite c1 (bvite c1 t1 e1) e2) (bvite c1 t1 e2))"},
    {name = "bv-ite-equal-cond-2",
     args = [("c1", false), ("t1", false), ("t2", false), ("e1", false)],
     conclusion = "(= (bvite c1 t1 (bvite c1 t2 e1)) (bvite c1 t1 e1))"},
    {name = "bv-ite-equal-cond-3",
     args = [("c1", false), ("t1", false), ("e1", false), ("t2", false),
       ("e2", false)],
     conclusion =
       "(= (bvite c1 (bvite c1 t1 e1) (bvite c1 t2 e2)) (bvite c1 t1 e2))"},
    {name = "bv-ite-merge-then-if",
     args = [("c1", false), ("c2", false), ("t1", false), ("e1", false)],
     conclusion =
       "(= (bvite c1 (bvite c2 t1 e1) t1) (bvite (bvand c1 (bvnot c2)) e1 \
       \t1))"},
    {name = "bv-ite-merge-else-if",
     args = [("c1", false), ("c2", false), ("t1", false), ("e1", false)],
     conclusion =
       "(= (bvite c1 (bvite c2 t1 e1) e1) (bvite (bvand c1 c2) t1 e1))"},
    {name = "bv-ite-merge-then-else",
     args = [("c1", false), ("c2", false), ("t1", false), ("e1", false)],
     conclusion =
       "(= (bvite c1 t1 (bvite c2 t1 e1)) (bvite (bvand (bvnot c1) (bvnot \
       \c2)) e1 t1))"},
    {name = "bv-ite-merge-else-else",
     args = [("c1", false), ("c2", false), ("t1", false), ("t2", false)],
     conclusion =
       "(= (bvite c1 t2 (bvite c2 t1 t2)) (bvite (bvand (bvnot c1) c2) t1 \
       \t2))"},
    {name = "bv-shl-by-const-0",
     args = [("x1", false), ("sz1", false)],
     conclusion = "(= (bvshl x1 (@bv 0 sz1)) x1)"},
    {name = "bv-shl-by-const-1",
     args = [("x1", false), ("amount1", false), ("sz1", false),
       ("en1", false)],
     conclusion =
       "(= (bvshl x1 (@bv amount1 sz1)) (concat (extract en1 0 x1) (@bv 0 \
       \amount1)))"},
    {name = "bv-shl-by-const-2",
     args = [("x1", false), ("amount1", false), ("sz1", false), ("w1", false)],
     conclusion = "(= (bvshl x1 (@bv amount1 sz1)) (@bv 0 w1))"},
    {name = "bv-lshr-by-const-0",
     args = [("x1", false), ("sz1", false)],
     conclusion = "(= (bvlshr x1 (@bv 0 sz1)) x1)"},
    {name = "bv-lshr-by-const-1",
     args = [("x1", false), ("amount1", false), ("sz1", false),
       ("nm1", false)],
     conclusion =
       "(= (bvlshr x1 (@bv amount1 sz1)) (concat (@bv 0 amount1) (extract nm1 \
       \amount1 x1)))"},
    {name = "bv-lshr-by-const-2",
     args = [("x1", false), ("amount1", false), ("sz1", false)],
     conclusion = "(= (bvlshr x1 (@bv amount1 sz1)) (@bv 0 sz1))"},
    {name = "bv-ashr-by-const-0",
     args = [("x1", false), ("sz1", false)],
     conclusion = "(= (bvashr x1 (@bv 0 sz1)) x1)"},
    {name = "bv-ashr-by-const-1",
     args = [("x1", false), ("amount1", false), ("sz1", false),
       ("nm1", false)],
     conclusion =
       "(= (bvashr x1 (@bv amount1 sz1)) (concat (repeat amount1 (extract nm1 \
       \nm1 x1)) (extract nm1 amount1 x1)))"},
    {name = "bv-ashr-by-const-2",
     args = [("x1", false), ("amount1", false), ("sz1", false),
       ("nm1", false), ("rn1", false)],
     conclusion =
       "(= (bvashr x1 (@bv amount1 sz1)) (repeat rn1 (extract nm1 nm1 x1)))"},
    {name = "bv-and-concat-pullup",
     args = [("xs1", true), ("ws1", true), ("y1", false), ("z1", false),
       ("ys1", true), ("nxm1", false), ("ny1", false), ("nym1", false)],
     conclusion =
       "(= (bvand xs1 (concat ys1 z1 y1) ws1) (eo::define ((_let_1 \
       \(eo::list_singleton_elim bvand (bvand xs1 ws1)))) (concat (bvand \
       \(extract nxm1 ny1 _let_1) (eo::list_singleton_elim concat (concat ys1 \
       \z1))) (bvand (extract nym1 0 _let_1) y1))))"},
    {name = "bv-or-concat-pullup",
     args = [("xs1", true), ("ws1", true), ("y1", false), ("z1", false),
       ("ys1", true), ("nxm1", false), ("ny1", false), ("nym1", false)],
     conclusion =
       "(= (bvor xs1 (concat ys1 z1 y1) ws1) (eo::define ((_let_1 \
       \(eo::list_singleton_elim bvor (bvor xs1 ws1)))) (concat (bvor \
       \(extract nxm1 ny1 _let_1) (eo::list_singleton_elim concat (concat ys1 \
       \z1))) (bvor (extract nym1 0 _let_1) y1))))"},
    {name = "bv-xor-concat-pullup",
     args = [("xs1", true), ("ws1", true), ("y1", false), ("z1", false),
       ("ys1", true), ("nxm1", false), ("ny1", false), ("nym1", false)],
     conclusion =
       "(= (bvxor xs1 (concat ys1 z1 y1) ws1) (eo::define ((_let_1 \
       \(eo::list_singleton_elim bvxor (bvxor xs1 ws1)))) (concat (bvxor \
       \(extract nxm1 ny1 _let_1) (eo::list_singleton_elim concat (concat ys1 \
       \z1))) (bvxor (extract nym1 0 _let_1) y1))))"},
    {name = "bv-and-concat-pullup2",
     args = [("xs1", true), ("ws1", true), ("y1", false), ("z1", false),
       ("ys1", true), ("nxm1", false), ("ny1", false), ("nym1", false)],
     conclusion =
       "(= (bvand xs1 (concat z1 y1 ys1) ws1) (eo::define ((_let_1 \
       \(eo::list_singleton_elim bvand (bvand xs1 ws1)))) (concat (bvand \
       \(extract nxm1 ny1 _let_1) z1) (bvand (extract nym1 0 _let_1) \
       \(eo::list_singleton_elim concat (concat y1 ys1))))))"},
    {name = "bv-or-concat-pullup2",
     args = [("xs1", true), ("ws1", true), ("y1", false), ("z1", false),
       ("ys1", true), ("nxm1", false), ("ny1", false), ("nym1", false)],
     conclusion =
       "(= (bvor xs1 (concat z1 y1 ys1) ws1) (eo::define ((_let_1 \
       \(eo::list_singleton_elim bvor (bvor xs1 ws1)))) (concat (bvor \
       \(extract nxm1 ny1 _let_1) z1) (bvor (extract nym1 0 _let_1) \
       \(eo::list_singleton_elim concat (concat y1 ys1))))))"},
    {name = "bv-xor-concat-pullup2",
     args = [("xs1", true), ("ws1", true), ("y1", false), ("z1", false),
       ("ys1", true), ("nxm1", false), ("ny1", false), ("nym1", false)],
     conclusion =
       "(= (bvxor xs1 (concat z1 y1 ys1) ws1) (eo::define ((_let_1 \
       \(eo::list_singleton_elim bvxor (bvxor xs1 ws1)))) (concat (bvxor \
       \(extract nxm1 ny1 _let_1) z1) (bvxor (extract nym1 0 _let_1) \
       \(eo::list_singleton_elim concat (concat y1 ys1))))))"},
    {name = "bv-and-concat-pullup3",
     args = [("xs1", true), ("ws1", true), ("y1", false), ("z1", false),
       ("u1", false), ("nxm1", false), ("nyu1", false), ("nyum1", false),
       ("nu1", false), ("num1", false)],
     conclusion =
       "(= (bvand xs1 (concat z1 y1 u1) ws1) (eo::define ((_let_1 \
       \(eo::list_singleton_elim bvand (bvand xs1 ws1)))) (concat (bvand \
       \(extract nxm1 nyu1 _let_1) z1) (bvand (extract nyum1 nu1 _let_1) y1) \
       \(bvand (extract num1 0 _let_1) u1))))"},
    {name = "bv-or-concat-pullup3",
     args = [("xs1", true), ("ws1", true), ("y1", false), ("z1", false),
       ("u1", false), ("nxm1", false), ("nyu1", false), ("nyum1", false),
       ("nu1", false), ("num1", false)],
     conclusion =
       "(= (bvor xs1 (concat z1 y1 u1) ws1) (eo::define ((_let_1 \
       \(eo::list_singleton_elim bvor (bvor xs1 ws1)))) (concat (bvor \
       \(extract nxm1 nyu1 _let_1) z1) (bvor (extract nyum1 nu1 _let_1) y1) \
       \(bvor (extract num1 0 _let_1) u1))))"},
    {name = "bv-xor-concat-pullup3",
     args = [("xs1", true), ("ws1", true), ("y1", false), ("z1", false),
       ("u1", false), ("nxm1", false), ("nyu1", false), ("nyum1", false),
       ("nu1", false), ("num1", false)],
     conclusion =
       "(= (bvxor xs1 (concat z1 y1 u1) ws1) (eo::define ((_let_1 \
       \(eo::list_singleton_elim bvxor (bvxor xs1 ws1)))) (concat (bvxor \
       \(extract nxm1 nyu1 _let_1) z1) (bvxor (extract nyum1 nu1 _let_1) y1) \
       \(bvxor (extract num1 0 _let_1) u1))))"},
    {name = "bv-xor-duplicate",
     args = [("x1", false), ("w1", false)],
     conclusion = "(= (bvxor x1 x1) (@bv 0 w1))"},
    {name = "bv-xor-ones",
     args = [("xs1", true), ("zs1", true), ("n1", false), ("w1", false)],
     conclusion =
       "(= (bvxor xs1 (@bv n1 w1) zs1) (bvnot (eo::list_singleton_elim bvxor \
       \(bvxor xs1 zs1))))"},
    {name = "bv-xor-not",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (bvxor (bvnot x1) (bvnot y1)) (bvxor x1 y1))"},
    {name = "bv-not-idemp",
     args = [("x1", false)],
     conclusion = "(= (bvnot (bvnot x1)) x1)"},
    {name = "bv-ult-zero-1",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (bvult (@bv 0 n1) x1) (not (= x1 (@bv 0 n1))))"},
    {name = "bv-ult-zero-2",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (bvult x1 (@bv 0 n1)) false)"},
    {name = "bv-ult-self",
     args = [("x1", false)],
     conclusion = "(= (bvult x1 x1) false)"},
    {name = "bv-lt-self",
     args = [("x1", false)],
     conclusion = "(= (bvslt x1 x1) false)"},
    {name = "bv-ule-self",
     args = [("x1", false)],
     conclusion = "(= (bvule x1 x1) true)"},
    {name = "bv-ule-zero",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (bvule x1 (@bv 0 n1)) (= x1 (@bv 0 n1)))"},
    {name = "bv-zero-ule",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (bvule (@bv 0 n1) x1) true)"},
    {name = "bv-sle-self",
     args = [("x1", false)],
     conclusion = "(= (bvsle x1 x1) true)"},
    {name = "bv-ule-max",
     args = [("x1", false), ("n1", false), ("w1", false)],
     conclusion = "(= (bvule x1 (@bv n1 w1)) true)"},
    {name = "bv-not-ult",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (not (bvult x1 y1)) (bvule y1 x1))"},
    {name = "bv-mult-pow2-1",
     args = [("xs1", true), ("ys1", true), ("z1", false), ("size1", false),
       ("n1", false), ("exponent1", false), ("u1", false)],
     conclusion =
       "(= (bvmul xs1 z1 (@bv n1 size1) ys1) (concat (extract u1 0 \
       \(eo::list_singleton_elim bvmul (bvmul xs1 z1 ys1))) (@bv 0 \
       \exponent1)))"},
    {name = "bv-mult-pow2-2",
     args = [("xs1", true), ("ys1", true), ("z1", false), ("size1", false),
       ("n1", false), ("exponent1", false), ("u1", false)],
     conclusion =
       "(= (bvmul xs1 z1 (@bv n1 size1) ys1) (concat (extract u1 0 (bvneg \
       \(eo::list_singleton_elim bvmul (bvmul xs1 z1 ys1)))) (@bv 0 \
       \exponent1)))"},
    {name = "bv-mult-pow2-2b",
     args = [("z1", false), ("size1", false), ("n1", false),
       ("exponent1", false), ("u1", false)],
     conclusion =
       "(= (bvmul z1 (@bv n1 size1)) (concat (extract u1 0 (bvneg z1)) (@bv 0 \
       \exponent1)))"},
    {name = "bv-extract-mult-leading-bit",
     args = [("high1", false), ("low1", false), ("x1i1", false),
       ("x1in1", false), ("x1", false), ("y1i1", false), ("y1in1", false),
       ("y1", false), ("w1", false)],
     conclusion =
       "(= (extract high1 low1 (bvmul (concat (@bv x1i1 x1in1) x1) (concat \
       \(@bv y1i1 y1in1) y1))) (@bv 0 w1))"},
    {name = "bv-udiv-pow2-not-one",
     args = [("x1", false), ("v1", false), ("n1", false), ("power1", false),
       ("nm1", false)],
     conclusion =
       "(= (bvudiv x1 (@bv v1 n1)) (concat (@bv 0 power1) (extract nm1 power1 \
       \x1)))"},
    {name = "bv-udiv-zero",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (bvudiv x1 (@bv 0 n1)) (bvnot (@bv 0 n1)))"},
    {name = "bv-udiv-one",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (bvudiv x1 (@bv 1 n1)) x1)"},
    {name = "bv-urem-pow2-not-one",
     args = [("x1", false), ("v1", false), ("n1", false), ("nmp1", false),
       ("pm1", false)],
     conclusion =
       "(= (bvurem x1 (@bv v1 n1)) (concat (@bv 0 nmp1) (extract pm1 0 x1)))"},
    {name = "bv-urem-one",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (bvurem x1 (@bv 1 n1)) (@bv 0 n1))"},
    {name = "bv-urem-self",
     args = [("x1", false), ("w1", false)],
     conclusion = "(= (bvurem x1 x1) (@bv 0 w1))"},
    {name = "bv-shl-zero",
     args = [("a1", false), ("n1", false)],
     conclusion = "(= (bvshl (@bv 0 n1) a1) (@bv 0 n1))"},
    {name = "bv-lshr-zero",
     args = [("a1", false), ("n1", false)],
     conclusion = "(= (bvlshr (@bv 0 n1) a1) (@bv 0 n1))"},
    {name = "bv-ashr-zero",
     args = [("a1", false), ("n1", false)],
     conclusion = "(= (bvashr (@bv 0 n1) a1) (@bv 0 n1))"},
    {name = "bv-ugt-urem",
     args = [("y1", false), ("x1", false), ("w1", false)],
     conclusion =
       "(= (bvugt (bvurem y1 x1) x1) (eo::define ((_let_1 (@bv 0 w1))) (and \
       \(= x1 _let_1) (bvugt y1 _let_1))))"},
    {name = "bv-ult-one",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (bvult x1 (@bv 1 n1)) (= x1 (@bv 0 n1)))"},
    {name = "bv-merge-sign-extend-1",
     args = [("x1", false), ("i1", false), ("j1", false), ("k1", false)],
     conclusion =
       "(= (sign_extend i1 (sign_extend j1 x1)) (sign_extend k1 x1))"},
    {name = "bv-merge-sign-extend-2",
     args = [("x1", false), ("i1", false), ("j1", false), ("k1", false)],
     conclusion =
       "(= (sign_extend i1 (zero_extend j1 x1)) (zero_extend k1 x1))"},
    {name = "bv-sign-extend-eq-const-1",
     args = [("x1", false), ("m1", false), ("c1", false), ("nm1", false),
       ("mp1", false), ("nm2", false), ("nmm1", false)],
     conclusion =
       "(= (= (sign_extend m1 x1) (@bv c1 nm1)) (eo::define ((_let_1 (@bv c1 \
       \nm1))) (eo::define ((_let_2 (@bv 0 mp1))) (eo::define ((_let_3 \
       \(extract nmm1 nm2 _let_1))) (and (or (= _let_3 _let_2) (= _let_3 \
       \(bvnot _let_2))) (= x1 (extract nm2 0 _let_1)))))))"},
    {name = "bv-sign-extend-eq-const-2",
     args = [("x1", false), ("m1", false), ("c1", false), ("nm1", false),
       ("mp1", false), ("nm2", false), ("nmm1", false)],
     conclusion =
       "(= (= (@bv c1 nm1) (sign_extend m1 x1)) (eo::define ((_let_1 (@bv c1 \
       \nm1))) (eo::define ((_let_2 (@bv 0 mp1))) (eo::define ((_let_3 \
       \(extract nmm1 nm2 _let_1))) (and (or (= _let_3 _let_2) (= _let_3 \
       \(bvnot _let_2))) (= x1 (extract nm2 0 _let_1)))))))"},
    {name = "bv-zero-extend-eq-const-1",
     args = [("x1", false), ("m1", false), ("c1", false), ("nm1", false),
       ("nm2", false), ("nmm1", false)],
     conclusion =
       "(= (= (zero_extend m1 x1) (@bv c1 nm1)) (eo::define ((_let_1 (@bv c1 \
       \nm1))) (and (= (extract nmm1 nm2 _let_1) (@bv 0 m1)) (= x1 (extract \
       \nm2 0 _let_1)))))"},
    {name = "bv-zero-extend-eq-const-2",
     args = [("x1", false), ("m1", false), ("c1", false), ("nm1", false),
       ("nm2", false), ("nmm1", false)],
     conclusion =
       "(= (= (@bv c1 nm1) (zero_extend m1 x1)) (eo::define ((_let_1 (@bv c1 \
       \nm1))) (and (= (extract nmm1 nm2 _let_1) (@bv 0 m1)) (= x1 (extract \
       \nm2 0 _let_1)))))"},
    {name = "bv-zero-extend-ult-const-1",
     args = [("x1", false), ("m1", false), ("c1", false), ("nm1", false),
       ("nm2", false)],
     conclusion =
       "(= (bvult (zero_extend m1 x1) (@bv c1 nm1)) (bvult x1 (extract nm2 0 \
       \(@bv c1 nm1))))"},
    {name = "bv-zero-extend-ult-const-2",
     args = [("x1", false), ("m1", false), ("c1", false), ("nm1", false),
       ("nm2", false)],
     conclusion =
       "(= (bvult (@bv c1 nm1) (zero_extend m1 x1)) (bvult (extract nm2 0 \
       \(@bv c1 nm1)) x1))"},
    {name = "bv-sign-extend-ult-const-1",
     args = [("x1", false), ("m1", false), ("c1", false), ("nm1", false),
       ("nm2", false)],
     conclusion =
       "(= (bvult (sign_extend m1 x1) (@bv c1 nm1)) (bvult x1 (extract nm2 0 \
       \(@bv c1 nm1))))"},
    {name = "bv-sign-extend-ult-const-2",
     args = [("x1", false), ("m1", false), ("c1", false), ("nm1", false),
       ("nm2", false)],
     conclusion =
       "(= (bvult (sign_extend m1 x1) (@bv c1 nm1)) (= (extract nm2 nm2 x1) \
       \(@bv 0 1)))"},
    {name = "bv-sign-extend-ult-const-3",
     args = [("x1", false), ("m1", false), ("c1", false), ("nm1", false),
       ("nm2", false)],
     conclusion =
       "(= (bvult (@bv c1 nm1) (sign_extend m1 x1)) (bvult (extract nm2 0 \
       \(@bv c1 nm1)) x1))"},
    {name = "bv-sign-extend-ult-const-4",
     args = [("x1", false), ("m1", false), ("c1", false), ("nm1", false),
       ("nm2", false)],
     conclusion =
       "(= (bvult (@bv c1 nm1) (sign_extend m1 x1)) (= (extract nm2 nm2 x1) \
       \(@bv 1 1)))"},
    {name = "sets-eq-singleton-emp",
     args = [("x1", false), ("y1", false), ("(Set @T0)", false)],
     conclusion = "(= (= x1 (set.singleton y1)) false)"},
    {name = "sets-member-singleton",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (set.member x1 (set.singleton y1)) (= x1 y1))"},
    {name = "sets-member-emp",
     args = [("x1", false), ("y1", false), ("(Set @T1)", false)],
     conclusion = "(= (set.member x1 y1) false)"},
    {name = "sets-subset-elim",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (set.subset x1 y1) (= (set.union x1 y1) y1))"},
    {name = "sets-union-comm",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (set.union x1 y1) (set.union y1 x1))"},
    {name = "sets-inter-comm",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (set.inter x1 y1) (set.inter y1 x1))"},
    {name = "sets-inter-emp1",
     args = [("x1", false), ("y1", false), ("(Set @T0)", false)],
     conclusion = "(= (set.inter x1 y1) x1)"},
    {name = "sets-inter-emp2",
     args = [("x1", false), ("y1", false), ("(Set @T1)", false)],
     conclusion = "(= (set.inter x1 y1) y1)"},
    {name = "sets-minus-emp1",
     args = [("x1", false), ("y1", false), ("(Set @T0)", false)],
     conclusion = "(= (set.minus x1 y1) x1)"},
    {name = "sets-minus-emp2",
     args = [("x1", false), ("y1", false), ("(Set @T1)", false)],
     conclusion = "(= (set.minus x1 y1) x1)"},
    {name = "sets-union-emp1",
     args = [("x1", false), ("y1", false), ("(Set @T0)", false)],
     conclusion = "(= (set.union x1 y1) y1)"},
    {name = "sets-union-emp2",
     args = [("x1", false), ("y1", false), ("(Set @T1)", false)],
     conclusion = "(= (set.union x1 y1) x1)"},
    {name = "sets-inter-member",
     args = [("x1", false), ("y1", false), ("z1", false)],
     conclusion =
       "(= (set.member x1 (set.inter y1 z1)) (and (set.member x1 y1) \
       \(set.member x1 z1)))"},
    {name = "sets-minus-member",
     args = [("x1", false), ("y1", false), ("z1", false)],
     conclusion =
       "(= (set.member x1 (set.minus y1 z1)) (and (set.member x1 y1) (not \
       \(set.member x1 z1))))"},
    {name = "sets-union-member",
     args = [("x1", false), ("y1", false), ("z1", false)],
     conclusion =
       "(= (set.member x1 (set.union y1 z1)) (or (set.member x1 y1) \
       \(set.member x1 z1)))"},
    {name = "sets-choose-singleton",
     args = [("x1", false)],
     conclusion = "(= (set.choose (set.singleton x1)) x1)"},
    {name = "sets-minus-self",
     args = [("x1", false), ("(Set @T0)", false)],
     conclusion = "(= (set.minus x1 x1) (as set.empty (Set @T0)))"},
    {name = "sets-is-empty-elim",
     args = [("x1", false), ("(Set @T0)", false)],
     conclusion = "(= (set.is_empty x1) (= x1 (as set.empty (Set @T0))))"},
    {name = "sets-is-singleton-elim",
     args = [("x1", false)],
     conclusion =
       "(= (set.is_singleton x1) (= x1 (set.singleton (set.choose x1))))"},
    {name = "str-eq-ctn-false",
     args = [("x1", true), ("x2", false), ("x3", true), ("y1", false)],
     conclusion = "(= (= (seq.++ x1 x2 x3) y1) false)"},
    {name = "str-eq-ctn-full-false1",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (= x1 y1) false)"},
    {name = "str-eq-ctn-full-false2",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (= x1 y1) false)"},
    {name = "str-eq-len-false",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (= x1 y1) false)"},
    {name = "str-substr-empty-str",
     args = [("x1", false), ("n1", false), ("m1", false)],
     conclusion = "(= (seq.extract x1 n1 m1) x1)"},
    {name = "str-substr-empty-range",
     args = [("x1", false), ("n1", false), ("m1", false),
       ("(Seq @T0)", false)],
     conclusion = "(= (seq.extract x1 n1 m1) ($seq_empty (Seq @T0)))"},
    {name = "str-substr-empty-start",
     args = [("x1", false), ("n1", false), ("m1", false),
       ("(Seq @T0)", false)],
     conclusion = "(= (seq.extract x1 n1 m1) ($seq_empty (Seq @T0)))"},
    {name = "str-substr-empty-start-neg",
     args = [("x1", false), ("n1", false), ("m1", false),
       ("(Seq @T0)", false)],
     conclusion = "(= (seq.extract x1 n1 m1) ($seq_empty (Seq @T0)))"},
    {name = "str-substr-substr-start-geq-len",
     args = [("x1", false), ("n1", false), ("m1", false), ("n2", false),
       ("m2", false), ("(Seq @T0)", false)],
     conclusion =
       "(= (seq.extract (seq.extract x1 n1 m1) n2 m2) ($seq_empty (Seq \
       \@T0)))"},
    {name = "str-substr-eq-empty",
     args = [("s1", false), ("r1", false), ("n1", false), ("m1", false)],
     conclusion = "(= (= (seq.extract s1 n1 m1) r1) (= s1 r1))"},
    {name = "str-substr-z-eq-empty-leq",
     args = [("s1", false), ("r1", false), ("m1", false)],
     conclusion = "(= (= (seq.extract s1 0 m1) r1) (<= m1 0))"},
    {name = "str-substr-eq-empty-leq-len",
     args = [("s1", false), ("emp1", false), ("n1", false), ("m1", false)],
     conclusion = "(= (= (seq.extract s1 n1 m1) emp1) (<= (seq.len s1) n1))"},
    {name = "str-len-replace-inv",
     args = [("t1", false), ("s1", false), ("r1", false)],
     conclusion = "(= (seq.len (seq.replace t1 s1 r1)) (seq.len t1))"},
    {name = "str-len-replace-all-inv",
     args = [("t1", false), ("s1", false), ("r1", false)],
     conclusion = "(= (seq.len (seq.replace_all t1 s1 r1)) (seq.len t1))"},
    {name = "str-len-update-inv",
     args = [("t1", false), ("n1", false), ("r1", false)],
     conclusion = "(= (seq.len (seq.update t1 n1 r1)) (seq.len t1))"},
    {name = "str-update-in-first-concat",
     args = [("t1", false), ("ts1", true), ("s1", false), ("n1", false),
       ("tpre1", false), ("tpost1", false)],
     conclusion =
       "(= (seq.update (seq.++ t1 ts1) n1 s1) (seq.++ tpre1 s1 tpost1 ts1))"},
    {name = "str-len-substr-in-range",
     args = [("s1", false), ("n1", false), ("m1", false)],
     conclusion = "(= (seq.len (seq.extract s1 n1 m1)) m1)"},
    {name = "str-concat-clash",
     args = [("s1", false), ("s2", true), ("t1", false), ("t2", true)],
     conclusion = "(= (= (seq.++ s1 s2) (seq.++ t1 t2)) false)"},
    {name = "str-concat-clash-rev",
     args = [("s1", false), ("s2", true), ("t1", false), ("t2", true)],
     conclusion = "(= (= (seq.++ s2 s1) (seq.++ t2 t1)) false)"},
    {name = "str-concat-clash2",
     args = [("s1", false), ("t1", false), ("t2", true)],
     conclusion = "(= (= s1 (seq.++ t1 t2)) false)"},
    {name = "str-concat-clash2-rev",
     args = [("s1", false), ("t1", false), ("t2", true)],
     conclusion = "(= (= s1 (seq.++ t2 t1)) false)"},
    {name = "str-concat-unify",
     args = [("s1", false), ("s2", false), ("s3", true), ("t1", false),
       ("t2", true)],
     conclusion =
       "(= (= (seq.++ s1 s2 s3) (seq.++ s1 t1 t2)) (= \
       \(eo::list_singleton_elim str.++ (seq.++ s2 s3)) \
       \(eo::list_singleton_elim str.++ (seq.++ t1 t2))))"},
    {name = "str-concat-unify-rev",
     args = [("s1", false), ("s2", false), ("s3", true), ("t1", false),
       ("t2", true)],
     conclusion =
       "(= (= (seq.++ s2 s3 s1) (seq.++ t1 t2 s1)) (= \
       \(eo::list_singleton_elim str.++ (seq.++ s2 s3)) \
       \(eo::list_singleton_elim str.++ (seq.++ t1 t2))))"},
    {name = "str-concat-unify-base",
     args = [("s1", false), ("t1", false), ("t2", true), ("(Seq @T0)", false)],
     conclusion =
       "(= (= s1 (seq.++ s1 t1 t2)) (= ($seq_empty (Seq @T0)) \
       \(eo::list_singleton_elim str.++ (seq.++ t1 t2))))"},
    {name = "str-concat-unify-base-rev",
     args = [("s1", false), ("t1", false), ("t2", true), ("(Seq @T0)", false)],
     conclusion =
       "(= (= s1 (seq.++ t1 t2 s1)) (= ($seq_empty (Seq @T0)) \
       \(eo::list_singleton_elim str.++ (seq.++ t1 t2))))"},
    {name = "str-prefixof-elim",
     args = [("s1", false), ("t1", false)],
     conclusion =
       "(= (seq.prefixof s1 t1) (= s1 (seq.extract t1 0 (seq.len s1))))"},
    {name = "str-suffixof-elim",
     args = [("s1", false), ("t1", false)],
     conclusion =
       "(= (seq.suffixof s1 t1) (eo::define ((_let_1 (seq.len s1))) (= s1 \
       \(seq.extract t1 (- (seq.len t1) _let_1) _let_1))))"},
    {name = "str-prefixof-eq",
     args = [("s1", false), ("t1", false)],
     conclusion = "(= (seq.prefixof s1 t1) (= s1 t1))"},
    {name = "str-suffixof-eq",
     args = [("s1", false), ("t1", false)],
     conclusion = "(= (seq.suffixof s1 t1) (= s1 t1))"},
    {name = "str-prefixof-one",
     args = [("s1", false), ("t1", false)],
     conclusion = "(= (seq.prefixof s1 t1) (seq.contains t1 s1))"},
    {name = "str-suffixof-one",
     args = [("s1", false), ("t1", false)],
     conclusion = "(= (seq.suffixof s1 t1) (seq.contains t1 s1))"},
    {name = "str-substr-combine1",
     args = [("s1", false), ("n1", false), ("m1", false), ("n2", false),
       ("m2", false)],
     conclusion =
       "(= (seq.extract (seq.extract s1 n1 m1) n2 m2) (seq.extract s1 (+ n1 \
       \n2) (- m1 n2)))"},
    {name = "str-substr-combine2",
     args = [("s1", false), ("n1", false), ("m1", false), ("n2", false),
       ("m2", false)],
     conclusion =
       "(= (seq.extract (seq.extract s1 n1 m1) n2 m2) (seq.extract s1 (+ n1 \
       \n2) m2))"},
    {name = "str-substr-combine3",
     args = [("s1", false), ("n1", false), ("m1", false), ("n2", false),
       ("m2", false)],
     conclusion =
       "(= (seq.extract (seq.extract s1 n1 m1) n2 m2) (seq.extract s1 (+ n1 \
       \n2) m2))"},
    {name = "str-substr-combine4",
     args = [("s1", false), ("n1", false), ("m1", false), ("n2", false),
       ("m2", false)],
     conclusion =
       "(= (seq.extract (seq.extract s1 n1 m1) n2 m2) (seq.extract s1 (+ n1 \
       \n2) (- m1 n2)))"},
    {name = "str-substr-concat1",
     args = [("s1", false), ("s2", true), ("n1", false), ("m1", false)],
     conclusion =
       "(= (seq.extract (seq.++ s1 s2) n1 m1) (seq.extract s1 n1 m1))"},
    {name = "str-substr-concat2",
     args = [("s1", false), ("s2", false), ("s3", true), ("n1", false),
       ("m1", false)],
     conclusion =
       "(= (seq.extract (seq.++ s1 s2 s3) n1 m1) (seq.extract \
       \(eo::list_singleton_elim str.++ (seq.++ s2 s3)) (- n1 (seq.len s1)) \
       \m1))"},
    {name = "str-substr-replace",
     args = [("s1", false), ("t1", false), ("r1", false), ("n1", false)],
     conclusion =
       "(= (seq.extract (seq.replace s1 t1 r1) 0 n1) (seq.replace \
       \(seq.extract s1 0 n1) t1 r1))"},
    {name = "str-substr-full",
     args = [("s1", false), ("n1", false)],
     conclusion = "(= (seq.extract s1 0 n1) s1)"},
    {name = "str-substr-full-eq",
     args = [("s1", false), ("n1", false)],
     conclusion = "(= (seq.extract s1 0 n1) s1)"},
    {name = "str-contains-refl",
     args = [("x1", false)],
     conclusion = "(= (seq.contains x1 x1) true)"},
    {name = "str-contains-concat-find",
     args = [("xs1", true), ("z1", false), ("y1", false), ("zs1", true)],
     conclusion = "(= (seq.contains (seq.++ xs1 z1 zs1) y1) true)"},
    {name = "str-contains-concat-find-contra",
     args = [("xs1", true), ("z1", false), ("y1", false), ("zs1", true)],
     conclusion = "(= (seq.contains y1 (seq.++ xs1 z1 zs1)) false)"},
    {name = "str-contains-split-char",
     args = [("x1", false), ("y1", false), ("z1", true), ("w1", false)],
     conclusion =
       "(= (seq.contains (seq.++ x1 y1 z1) w1) (or (seq.contains x1 w1) \
       \(seq.contains (eo::list_singleton_elim str.++ (seq.++ y1 z1)) w1)))"},
    {name = "str-contains-leq-len-eq",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (seq.contains x1 y1) (= x1 y1))"},
    {name = "str-contains-emp",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (seq.contains x1 y1) true)"},
    {name = "str-contains-char",
     args = [("x1", false), ("y1", false), ("(Seq @T0)", false)],
     conclusion =
       "(= (seq.contains x1 y1) (or (= ($seq_empty (Seq @T0)) y1) (= x1 \
       \y1)))"},
    {name = "str-at-elim",
     args = [("x1", false), ("n1", false)],
     conclusion = "(= (seq.at x1 n1) (seq.extract x1 n1 1))"},
    {name = "str-replace-self",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (seq.replace t1 t1 s1) s1)"},
    {name = "str-replace-id",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (seq.replace t1 s1 s1) t1)"},
    {name = "str-replace-prefix",
     args = [("t1", false), ("t2", false), ("r1", true), ("s1", false)],
     conclusion =
       "(= (seq.replace (seq.++ t1 t2 r1) t1 s1) (seq.++ s1 t2 r1))"},
    {name = "str-replace-no-contains",
     args = [("t1", false), ("s1", false), ("r1", false)],
     conclusion = "(= (seq.replace t1 s1 r1) t1)"},
    {name = "str-replace-find-base",
     args = [("t1", false), ("s1", false), ("r1", false), ("tpre1", false),
       ("tpost1", false)],
     conclusion = "(= (seq.replace t1 s1 r1) (seq.++ tpre1 r1 tpost1))"},
    {name = "str-replace-find-first-concat",
     args = [("t1", false), ("ts1", true), ("s1", false), ("r1", false),
       ("tpre1", false), ("tpost1", false)],
     conclusion =
       "(= (seq.replace (seq.++ t1 ts1) s1 r1) (seq.++ tpre1 r1 tpost1 ts1))"},
    {name = "str-replace-empty",
     args = [("t1", false), ("s1", false), ("r1", false)],
     conclusion = "(= (seq.replace t1 r1 s1) (seq.++ s1 t1))"},
    {name = "str-replace-one-pre",
     args = [("t1", false), ("s1", false), ("r1", false), ("ts1", true),
       ("ss1", true)],
     conclusion =
       "(= (seq.replace (seq.++ ts1 t1 ss1 t1) s1 r1) (seq.++ (seq.replace \
       \(eo::list_singleton_elim str.++ (seq.++ ts1 t1 ss1)) s1 r1) t1))"},
    {name = "str-replace-find-pre",
     args = [("t1", false), ("r1", false), ("ts1", true), ("ss1", true)],
     conclusion =
       "(= (seq.replace (seq.++ ts1 t1 ss1) t1 r1) (eo::list_singleton_elim \
       \str.++ (seq.++ (seq.replace (eo::list_singleton_elim str.++ (seq.++ \
       \ts1 t1)) t1 r1) ss1)))"},
    {name = "str-replace-all-no-contains",
     args = [("t1", false), ("s1", false), ("r1", false)],
     conclusion = "(= (seq.replace_all t1 s1 r1) t1)"},
    {name = "str-replace-all-empty",
     args = [("t1", false), ("s1", false), ("r1", false)],
     conclusion = "(= (seq.replace_all t1 s1 r1) t1)"},
    {name = "str-replace-all-id",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (seq.replace_all t1 s1 s1) t1)"},
    {name = "str-replace-all-self",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (seq.replace_all t1 t1 s1) s1)"},
    {name = "str-replace-re-none",
     args = [("t1", false), ("r1", false)],
     conclusion = "(= (str.replace_re t1 re.none r1) t1)"},
    {name = "str-replace-re-all-none",
     args = [("t1", false), ("r1", false)],
     conclusion = "(= (str.replace_re_all t1 re.none r1) t1)"},
    {name = "str-len-concat-rec",
     args = [("s1", false), ("s2", false), ("s3", true)],
     conclusion =
       "(= (seq.len (seq.++ s1 s2 s3)) (+ (seq.len s1) (seq.len \
       \(eo::list_singleton_elim str.++ (seq.++ s2 s3)))))"},
    {name = "str-len-eq-zero-concat-rec",
     args = [("s1", false), ("s2", false), ("s3", true), ("(Seq @T0)", false)],
     conclusion =
       "(= (= (seq.len (seq.++ s1 s2 s3)) 0) (and (= s1 ($seq_empty (Seq \
       \@T0))) (= (seq.len (eo::list_singleton_elim str.++ (seq.++ s2 s3))) \
       \0)))"},
    {name = "str-len-eq-zero-base",
     args = [("s1", false), ("(Seq @T0)", false)],
     conclusion = "(= (= (seq.len s1) 0) (= s1 ($seq_empty (Seq @T0))))"},
    {name = "str-indexof-self",
     args = [("t1", false), ("n1", false), ("(Seq @T0)", false)],
     conclusion =
       "(= (seq.indexof t1 t1 n1) (eo::define ((_let_1 ($seq_empty (Seq \
       \@T0)))) (seq.indexof _let_1 _let_1 n1)))"},
    {name = "str-indexof-no-contains",
     args = [("t1", false), ("s1", false), ("n1", false)],
     conclusion = "(= (seq.indexof t1 s1 n1) -1)"},
    {name = "str-indexof-oob",
     args = [("t1", false), ("s1", false), ("n1", false)],
     conclusion = "(= (seq.indexof t1 s1 n1) -1)"},
    {name = "str-indexof-oob2",
     args = [("t1", false), ("s1", false), ("n1", false)],
     conclusion = "(= (seq.indexof t1 s1 n1) -1)"},
    {name = "str-indexof-contains-pre",
     args = [("t1", false), ("t2", true), ("s1", false), ("n1", false)],
     conclusion =
       "(= (seq.indexof (seq.++ t1 t2) s1 n1) (seq.indexof t1 s1 n1))"},
    {name = "str-indexof-contains-concat-pre",
     args = [("t1", true), ("t2", false), ("t3", true), ("s1", false)],
     conclusion =
       "(= (seq.indexof (seq.++ t1 t2 s1 t3) t2 0) (seq.indexof \
       \(eo::list_singleton_elim str.++ (seq.++ t1 t2)) t2 0))"},
    {name = "str-indexof-find-emp",
     args = [("t1", false), ("emp1", false), ("n1", false)],
     conclusion = "(= (seq.indexof t1 emp1 n1) n1)"},
    {name = "str-indexof-eq-irr",
     args = [("t1", false), ("s1", false), ("r1", false), ("n1", false)],
     conclusion =
       "(= (= (seq.indexof t1 s1 n1) (seq.indexof r1 s1 n1)) true)"},
    {name = "str-indexof-re-none",
     args = [("t1", false), ("n1", false)],
     conclusion = "(= (str.indexof_re t1 re.none n1) -1)"},
    {name = "str-indexof-re-emp-re",
     args = [("t1", false), ("r1", false), ("n1", false)],
     conclusion = "(= (str.indexof_re t1 r1 n1) n1)"},
    {name = "str-to-lower-concat",
     args = [("s1", false), ("s2", false), ("s3", true)],
     conclusion =
       "(= (str.to_lower (str.++ s1 s2 s3)) (str.++ (str.to_lower s1) \
       \(str.to_lower (eo::list_singleton_elim str.++ (str.++ s2 s3)))))"},
    {name = "str-to-upper-concat",
     args = [("s1", false), ("s2", false), ("s3", true)],
     conclusion =
       "(= (str.to_upper (str.++ s1 s2 s3)) (str.++ (str.to_upper s1) \
       \(str.to_upper (eo::list_singleton_elim str.++ (str.++ s2 s3)))))"},
    {name = "str-to-lower-upper",
     args = [("s1", false)],
     conclusion = "(= (str.to_lower (str.to_upper s1)) (str.to_lower s1))"},
    {name = "str-to-upper-lower",
     args = [("s1", false)],
     conclusion = "(= (str.to_upper (str.to_lower s1)) (str.to_upper s1))"},
    {name = "str-to-lower-len",
     args = [("s1", false)],
     conclusion = "(= (str.len (str.to_lower s1)) (str.len s1))"},
    {name = "str-to-upper-len",
     args = [("s1", false)],
     conclusion = "(= (str.len (str.to_upper s1)) (str.len s1))"},
    {name = "str-to-lower-from-int",
     args = [("n1", false)],
     conclusion = "(= (str.to_lower (str.from_int n1)) (str.from_int n1))"},
    {name = "str-to-upper-from-int",
     args = [("n1", false)],
     conclusion = "(= (str.to_upper (str.from_int n1)) (str.from_int n1))"},
    {name = "str-to-int-concat-neg-one",
     args = [("s1", true), ("s2", false), ("s3", true)],
     conclusion = "(= (str.to_int (str.++ s1 s2 s3)) -1)"},
    {name = "str-is-digit-elim",
     args = [("s1", false)],
     conclusion =
       "(= (str.is_digit s1) (eo::define ((_let_1 (str.to_code s1))) (and (<= \
       \48 _let_1) (<= _let_1 57))))"},
    {name = "str-leq-empty",
     args = [("s1", false)],
     conclusion = "(= (str.<= \"\" s1) true)"},
    {name = "str-leq-empty-eq",
     args = [("s1", false)],
     conclusion = "(= (str.<= s1 \"\") (= s1 \"\"))"},
    {name = "str-leq-concat-false",
     args = [("s1", true), ("t1", false), ("s2", false), ("t2", true),
       ("s3", true)],
     conclusion = "(= (str.<= (str.++ s1 t1 t2) (str.++ s1 s2 s3)) false)"},
    {name = "str-leq-concat-true",
     args = [("s1", true), ("t1", false), ("s2", false), ("t2", true),
       ("s3", true)],
     conclusion = "(= (str.<= (str.++ s1 t1 t2) (str.++ s1 s2 s3)) true)"},
    {name = "str-leq-concat-base-1",
     args = [("t1", false), ("t2", true), ("s1", false)],
     conclusion = "(= (str.<= (str.++ t1 t2) s1) (str.<= t1 s1))"},
    {name = "str-leq-concat-base-2",
     args = [("t1", false), ("s1", false), ("s2", true)],
     conclusion = "(= (str.<= t1 (str.++ s1 s2)) (str.<= t1 s1))"},
    {name = "str-lt-elim",
     args = [("s1", false), ("t1", false)],
     conclusion = "(= (str.< s1 t1) (and (not (= s1 t1)) (str.<= s1 t1)))"},
    {name = "str-from-int-no-ctn-nondigit",
     args = [("n1", false), ("s1", false)],
     conclusion = "(= (str.contains (str.from_int n1) s1) false)"},
    {name = "str-substr-ctn-contra",
     args = [("t1", false), ("s1", false), ("n1", false), ("m1", false)],
     conclusion = "(= (seq.contains (seq.extract t1 n1 m1) s1) false)"},
    {name = "str-substr-ctn",
     args = [("s1", false), ("n1", false), ("m1", false)],
     conclusion = "(= (seq.contains s1 (seq.extract s1 n1 m1)) true)"},
    {name = "str-replace-dual-ctn",
     args = [("s1", false), ("t1", false), ("r1", false), ("u1", false)],
     conclusion = "(= (seq.contains (seq.replace s1 t1 r1) u1) true)"},
    {name = "str-replace-dual-ctn-false",
     args = [("s1", false), ("t1", false), ("r1", false), ("u1", false)],
     conclusion = "(= (seq.contains s1 (seq.replace t1 r1 u1)) false)"},
    {name = "str-replace-self-ctn-simp",
     args = [("s1", false), ("t1", false)],
     conclusion =
       "(= (seq.contains s1 (seq.replace t1 s1 t1)) (seq.contains s1 t1))"},
    {name = "str-replace-emp-ctn-src",
     args = [("s1", false), ("t1", false), ("emp1", false)],
     conclusion =
       "(= (seq.contains s1 (seq.replace emp1 s1 t1)) (= emp1 (seq.replace \
       \emp1 s1 t1)))"},
    {name = "str-substr-char-start-eq-len",
     args = [("x1", false), ("n1", false), ("(Seq @T0)", false)],
     conclusion = "(= (seq.extract x1 n1 n1) ($seq_empty (Seq @T0)))"},
    {name = "str-contains-repl-char",
     args = [("x1", false), ("y1", false), ("z1", false), ("w1", false)],
     conclusion =
       "(= (seq.contains (seq.replace x1 y1 z1) w1) (or (seq.contains x1 w1) \
       \(and (seq.contains x1 y1) (seq.contains z1 w1))))"},
    {name = "str-contains-repl-self-tgt-char",
     args = [("x1", false), ("y1", false), ("w1", false)],
     conclusion =
       "(= (seq.contains (seq.replace x1 y1 x1) w1) (seq.contains x1 w1))"},
    {name = "str-contains-repl-self",
     args = [("x1", false), ("y1", false)],
     conclusion =
       "(= (seq.contains (seq.replace x1 y1 x1) y1) (seq.contains x1 y1))"},
    {name = "str-contains-repl-tgt",
     args = [("x1", false), ("y1", false), ("z1", false)],
     conclusion =
       "(= (seq.contains (seq.replace x1 y1 z1) z1) (or (seq.contains x1 y1) \
       \(seq.contains x1 z1)))"},
    {name = "str-repl-repl-len-id",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (seq.replace x1 y1 x1) x1)"},
    {name = "str-repl-repl-src-tgt-no-ctn",
     args = [("x1", false), ("y1", false), ("z1", false), ("w1", false)],
     conclusion =
       "(= (seq.replace x1 w1 (seq.replace z1 x1 y1)) (seq.replace x1 w1 \
       \z1))"},
    {name = "str-repl-repl-tgt-self",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (seq.replace x1 y1 (seq.replace y1 x1 y1)) x1)"},
    {name = "str-repl-repl-tgt-no-ctn",
     args = [("x1", false), ("y1", false), ("z1", false), ("w1", false)],
     conclusion = "(= (seq.replace x1 y1 (seq.replace y1 z1 w1)) x1)"},
    {name = "str-repl-repl-src-self",
     args = [("x1", false), ("y1", false), ("z1", false)],
     conclusion =
       "(= (seq.replace x1 (seq.replace y1 x1 y1) z1) (seq.replace x1 y1 \
       \z1))"},
    {name = "str-repl-repl-src-inv-no-ctn1",
     args = [("x1", false), ("y1", false), ("z1", false)],
     conclusion =
       "(= (seq.replace x1 (seq.replace y1 x1 z1) y1) (seq.replace x1 y1 \
       \y1))"},
    {name = "str-repl-repl-src-inv-no-ctn2",
     args = [("x1", false), ("y1", false), ("z1", false)],
     conclusion =
       "(= (seq.replace x1 (seq.replace y1 x1 z1) x1) (seq.replace x1 y1 \
       \x1))"},
    {name = "str-repl-repl-src-inv-no-ctn3",
     args = [("x1", false), ("y1", false), ("z1", false), ("w1", false),
       ("u1", false)],
     conclusion =
       "(= (seq.replace x1 (seq.replace y1 z1 w1) u1) (seq.replace x1 y1 \
       \u1))"},
    {name = "str-repl-repl-dual-self",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (seq.replace x1 (seq.replace x1 y1 x1) x1) x1)"},
    {name = "str-repl-repl-dual-ite1",
     args = [("x1", false), ("y1", false), ("z1", false), ("w1", false)],
     conclusion =
       "(= (seq.replace x1 (seq.replace x1 y1 z1) w1) (ite (seq.contains x1 \
       \y1) x1 w1))"},
    {name = "str-repl-repl-dual-ite2",
     args = [("x1", false), ("y1", false), ("z1", false), ("w1", false)],
     conclusion =
       "(= (seq.replace x1 (seq.replace x1 y1 z1) w1) (ite (seq.contains x1 \
       \y1) x1 w1))"},
    {name = "str-repl-repl-lookahead-id-simp",
     args = [("y1", false), ("z1", false), ("w1", false)],
     conclusion =
       "(= (seq.replace (seq.replace y1 w1 y1) y1 z1) (seq.replace \
       \(seq.replace y1 w1 z1) y1 z1))"},
    {name = "re-all-elim",
     args = [],
     conclusion = "(= re.all (re.* re.allchar))"},
    {name = "re-opt-elim",
     args = [("x1", false)],
     conclusion = "(= (re.opt x1) (re.union (str.to_re \"\") x1))"},
    {name = "re-diff-elim",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (re.diff x1 y1) (re.inter x1 (re.comp y1)))"},
    {name = "re-plus-elim",
     args = [("x1", false)],
     conclusion = "(= (re.+ x1) (re.++ x1 (re.* x1)))"},
    {name = "re-repeat-elim",
     args = [("n1", false), ("x1", false)],
     conclusion = "(= (re.^ n1 x1) (re.loop n1 n1 x1))"},
    {name = "re-concat-star-swap",
     args = [("xs1", true), ("r1", false), ("ys1", true)],
     conclusion =
       "(= (re.++ xs1 (re.* r1) r1 ys1) (re.++ xs1 r1 (re.* r1) ys1))"},
    {name = "re-concat-star-repeat",
     args = [("xs1", true), ("r1", false), ("ys1", true)],
     conclusion =
       "(= (eo::define ((_let_1 (re.* r1))) (re.++ xs1 _let_1 _let_1 ys1)) \
       \(eo::list_singleton_elim re.++ (re.++ xs1 (re.* r1) ys1)))"},
    {name = "re-concat-star-subsume1",
     args = [("xs1", true), ("r1", false), ("ys1", true)],
     conclusion =
       "(= (re.++ xs1 (re.* r1) (re.* re.allchar) ys1) \
       \(eo::list_singleton_elim re.++ (re.++ xs1 (re.* re.allchar) ys1)))"},
    {name = "re-concat-star-subsume2",
     args = [("xs1", true), ("r1", false), ("ys1", true)],
     conclusion =
       "(= (re.++ xs1 (re.* re.allchar) (re.* r1) ys1) \
       \(eo::list_singleton_elim re.++ (re.++ xs1 (re.* re.allchar) ys1)))"},
    {name = "re-concat-merge",
     args = [("xs1", true), ("s1", false), ("t1", false), ("ys1", true)],
     conclusion =
       "(= (re.++ xs1 (str.to_re s1) (str.to_re t1) ys1) \
       \(eo::list_singleton_elim re.++ (re.++ xs1 (str.to_re (str.++ s1 t1)) \
       \ys1)))"},
    {name = "re-union-all",
     args = [("xs1", true), ("ys1", true)],
     conclusion =
       "(= (re.union xs1 (re.* re.allchar) ys1) (re.* re.allchar))"},
    {name = "re-union-const-elim",
     args = [("r1", false), ("s1", false)],
     conclusion = "(= (re.union (str.to_re s1) r1) r1)"},
    {name = "re-inter-all",
     args = [("xs1", true), ("ys1", true)],
     conclusion =
       "(= (re.inter xs1 (re.* re.allchar) ys1) (eo::list_singleton_elim \
       \re.inter (re.inter xs1 ys1)))"},
    {name = "re-star-none",
     args = [],
     conclusion = "(= (re.* re.none) (str.to_re \"\"))"},
    {name = "re-star-emp",
     args = [],
     conclusion = "(= (re.* (str.to_re \"\")) (str.to_re \"\"))"},
    {name = "re-star-star",
     args = [("x1", false)],
     conclusion = "(= (re.* (re.* x1)) (re.* x1))"},
    {name = "re-range-refl",
     args = [("s1", false)],
     conclusion = "(= (re.range s1 s1) (str.to_re s1))"},
    {name = "re-range-emp",
     args = [("s1", false), ("t1", false)],
     conclusion = "(= (re.range s1 t1) re.none)"},
    {name = "re-range-non-singleton-1",
     args = [("s1", false), ("t1", false)],
     conclusion = "(= (re.range s1 t1) re.none)"},
    {name = "re-range-non-singleton-2",
     args = [("s1", false), ("t1", false)],
     conclusion = "(= (re.range s1 t1) re.none)"},
    {name = "re-star-union-char",
     args = [("x1", true), ("y1", true)],
     conclusion = "(= (re.* (re.union x1 re.allchar y1)) (re.* re.allchar))"},
    {name = "re-star-union-drop-emp",
     args = [("x1", true), ("y1", true)],
     conclusion =
       "(= (re.* (re.union x1 (str.to_re \"\") y1)) (re.* \
       \(eo::list_singleton_elim re.union (re.union x1 y1))))"},
    {name = "re-loop-neg",
     args = [("n1", false), ("m1", false), ("r1", false)],
     conclusion = "(= (re.loop n1 m1 r1) re.none)"},
    {name = "re-inter-cstring",
     args = [("x1", false), ("ys1", true), ("s1", false)],
     conclusion = "(= (re.inter (str.to_re s1) x1 ys1) (str.to_re s1))"},
    {name = "re-inter-cstring-neg",
     args = [("x1", false), ("ys1", true), ("s1", false)],
     conclusion = "(= (re.inter (str.to_re s1) x1 ys1) re.none)"},
    {name = "str-substr-len-include",
     args = [("s1", false), ("s2", true), ("n1", false), ("m1", false)],
     conclusion =
       "(= (seq.extract (seq.++ s1 s2) n1 m1) (seq.extract s1 n1 m1))"},
    {name = "str-substr-len-include-pre",
     args = [("s1", false), ("s2", false), ("s3", true), ("n1", false)],
     conclusion =
       "(= (seq.extract (seq.++ s1 s2 s3) 0 n1) (seq.++ s1 (seq.extract \
       \(eo::list_singleton_elim str.++ (seq.++ s2 s3)) 0 (- n1 (seq.len \
       \s1)))))"},
    {name = "str-substr-len-norm",
     args = [("s1", false), ("n1", false), ("m1", false)],
     conclusion =
       "(= (seq.extract s1 n1 m1) (seq.extract s1 n1 (seq.len s1)))"},
    {name = "seq-len-rev",
     args = [("x1", false)],
     conclusion = "(= (seq.len (seq.rev x1)) (seq.len x1))"},
    {name = "seq-rev-rev",
     args = [("x1", false)],
     conclusion = "(= (seq.rev (seq.rev x1)) x1)"},
    {name = "seq-rev-concat",
     args = [("x1", false), ("y1", true), ("z1", false)],
     conclusion =
       "(= (seq.rev (seq.++ x1 y1 z1)) (seq.++ (seq.rev z1) (seq.rev \
       \(eo::list_singleton_elim str.++ (seq.++ x1 y1)))))"},
    {name = "str-eq-repl-self-emp",
     args = [("x1", false), ("y1", false), ("emp1", false)],
     conclusion = "(= (= (seq.replace x1 y1 x1) emp1) (= x1 emp1))"},
    {name = "str-eq-repl-no-change",
     args = [("x1", false), ("y1", false), ("z1", false)],
     conclusion =
       "(= (= (seq.replace x1 y1 z1) x1) (not (seq.contains x1 y1)))"},
    {name = "str-eq-repl-tgt-eq-len",
     args = [("x1", false), ("y1", false), ("z1", false)],
     conclusion =
       "(= (= (seq.replace x1 y1 z1) z1) (or (= x1 y1) (= x1 z1)))"},
    {name = "str-eq-repl-len-one-emp-prefix",
     args = [("x1", false), ("y1", false), ("emp1", false)],
     conclusion =
       "(= (= (seq.replace x1 y1 emp1) emp1) (seq.prefixof x1 y1))"},
    {name = "str-eq-repl-emp-tgt-nemp",
     args = [("x1", false), ("y1", false), ("z1", false), ("emp1", false)],
     conclusion =
       "(= (= (seq.replace x1 y1 z1) emp1) (and (= x1 emp1) (not (= y1 \
       \emp1))))"},
    {name = "str-eq-repl-nemp-src-emp",
     args = [("x1", false), ("y1", false), ("z1", false), ("emp1", false)],
     conclusion =
       "(= (= (seq.replace emp1 x1 y1) z1) (and (= x1 emp1) (= y1 z1)))"},
    {name = "str-eq-repl-self-src",
     args = [("x1", false), ("y1", false)],
     conclusion = "(= (= (seq.replace x1 y1 x1) y1) (= x1 y1))"},
    {name = "seq-len-unit",
     args = [("x1", false)],
     conclusion = "(= (seq.len (seq.unit x1)) 1)"},
    {name = "seq-nth-unit",
     args = [("x1", false)],
     conclusion = "(= (seq.nth (seq.unit x1) 0) x1)"},
    {name = "seq-rev-unit",
     args = [("x1", false)],
     conclusion = "(= (seq.rev (seq.unit x1)) (seq.unit x1))"},
    {name = "re-in-empty",
     args = [("t1", false)],
     conclusion = "(= (str.in_re t1 re.none) false)"},
    {name = "re-in-sigma",
     args = [("t1", false)],
     conclusion = "(= (str.in_re t1 re.allchar) (= (str.len t1) 1))"},
    {name = "re-in-sigma-star",
     args = [("t1", false)],
     conclusion = "(= (str.in_re t1 (re.* re.allchar)) true)"},
    {name = "re-in-cstring",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (str.in_re t1 (str.to_re s1)) (= t1 s1))"},
    {name = "re-in-comp",
     args = [("t1", false), ("r1", false)],
     conclusion = "(= (str.in_re t1 (re.comp r1)) (not (str.in_re t1 r1)))"},
    {name = "str-in-re-union-elim",
     args = [("s1", false), ("r1", false), ("r2", false), ("rs1", true)],
     conclusion =
       "(= (str.in_re s1 (re.union r1 r2 rs1)) (or (str.in_re s1 r1) \
       \(str.in_re s1 (eo::list_singleton_elim re.union (re.union r2 \
       \rs1)))))"},
    {name = "str-in-re-inter-elim",
     args = [("s1", false), ("r1", false), ("r2", false), ("rs1", true)],
     conclusion =
       "(= (str.in_re s1 (re.inter r1 r2 rs1)) (and (str.in_re s1 r1) \
       \(str.in_re s1 (eo::list_singleton_elim re.inter (re.inter r2 \
       \rs1)))))"},
    {name = "str-in-re-range-elim",
     args = [("s1", false), ("c1", false), ("c2", false)],
     conclusion =
       "(= (str.in_re s1 (re.range c1 c2)) (eo::define ((_let_1 (str.to_code \
       \s1))) (and (<= (str.to_code c1) _let_1) (<= _let_1 (str.to_code \
       \c2)))))"},
    {name = "str-in-re-contains",
     args = [("t1", false), ("s1", false)],
     conclusion =
       "(= (eo::define ((_let_1 (re.* re.allchar))) (str.in_re t1 (re.++ \
       \_let_1 (str.to_re s1) _let_1))) (str.contains t1 s1))"},
    {name = "str-in-re-from-int-nemp-dig-range",
     args = [("n1", false)],
     conclusion =
       "(= (eo::define ((_let_1 (re.range \"0\" \"9\"))) (str.in_re \
       \(str.from_int n1) (re.++ _let_1 (re.* _let_1)))) true)"},
    {name = "str-in-re-from-int-dig-range",
     args = [("n1", false)],
     conclusion =
       "(= (str.in_re (str.from_int n1) (re.* (re.range \"0\" \"9\"))) true)"},
    {name = "eq-refl",
     args = [("t1", false)],
     conclusion = "(= (= t1 t1) true)"},
    {name = "eq-symm",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (= t1 s1) (= s1 t1))"},
    {name = "eq-cond-deq",
     args = [("t1", false), ("s1", false), ("r1", false)],
     conclusion =
       "(= (= (= t1 s1) (= t1 r1)) (and (not (= t1 s1)) (not (= t1 r1))))"},
    {name = "eq-ite-lift",
     args = [("C1", false), ("t1", false), ("s1", false), ("r1", false)],
     conclusion = "(= (= (ite C1 t1 s1) r1) (ite C1 (= t1 r1) (= s1 r1)))"},
    {name = "distinct-binary-elim",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (distinct t1 s1) (not (= t1 s1)))"},
    {name = "uf-bv2nat-int2bv",
     args = [("w1", false), ("t1", false)],
     conclusion = "(= (int_to_bv w1 (ubv_to_int t1)) t1)"},
    {name = "uf-bv2nat-int2bv-extend",
     args = [("w1", false), ("t1", false), ("n1", false)],
     conclusion = "(= (int_to_bv w1 (ubv_to_int t1)) (concat (@bv 0 n1) t1))"},
    {name = "uf-bv2nat-int2bv-extract",
     args = [("w1", false), ("t1", false), ("wm1", false)],
     conclusion = "(= (int_to_bv w1 (ubv_to_int t1)) (extract wm1 0 t1))"},
    {name = "uf-int2bv-bv2nat",
     args = [("w1", false), ("t1", false)],
     conclusion =
       "(= (ubv_to_int (int_to_bv w1 t1)) (mod_total t1 (int.pow2 w1)))"},
    {name = "uf-bv2nat-geq-elim",
     args = [("x1", false), ("n1", false), ("w1", false)],
     conclusion =
       "(= (>= (ubv_to_int x1) n1) (ite (>= n1 (int.pow2 w1)) false (ite (< \
       \n1 0) true (bvuge x1 (int_to_bv w1 n1)))))"},
    {name = "uf-int2bv-bvult-equiv",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (bvult t1 s1) (< (ubv_to_int t1) (ubv_to_int s1)))"},
    {name = "uf-int2bv-bvule-equiv",
     args = [("t1", false), ("s1", false)],
     conclusion = "(= (bvule t1 s1) (<= (ubv_to_int t1) (ubv_to_int s1)))"},
    {name = "uf-sbv-to-int-elim",
     args = [("t1", false), ("wm1", false), ("n1", false)],
     conclusion =
       "(= (sbv_to_int t1) (eo::define ((_let_1 (ubv_to_int t1))) (ite (= \
       \(extract wm1 wm1 t1) (@bv 0 1)) _let_1 (- _let_1 n1))))"}
  ]

end
