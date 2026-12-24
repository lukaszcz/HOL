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

  local
    (* A line per rule: name, conclusion and args, separated by tabs; ":"
       marks a :list argument.  It is one string because loading a list of
       426 records takes several times as long. *)
    val table = "\
    \arith-div-total-zero-real\t(= (/_total t1 0/1) 0/1)\tt1\n\
    \arith-div-total-zero-int\t(= (/_total t1 0) 0/1)\tt1\n\
    \arith-int-div-total\t(= (div t1 s1) (div_total t1 s1))\tt1\ts1\n\
    \arith-int-div-total-one\t(= (div_total t1 1) t1)\tt1\n\
    \arith-int-div-total-zero\t(= (div_total t1 0) 0)\tt1\n\
    \arith-int-div-total-neg\t(= (div_total t1 s1) (- (div_total t1 (- s1))))\
    \\tt1\ts1\n\
    \arith-int-mod-total\t(= (mod t1 s1) (mod_total t1 s1))\tt1\ts1\n\
    \arith-int-mod-total-one\t(= (mod_total t1 1) 0)\tt1\n\
    \arith-int-mod-total-zero\t(= (mod_total t1 0) t1)\tt1\n\
    \arith-int-mod-total-neg\t(= (mod_total t1 s1) (mod_total t1 (- s1)))\tt1\
    \\ts1\n\
    \arith-elim-gt\t(= (> t1 s1) (not (>= s1 t1)))\tt1\ts1\n\
    \arith-elim-lt\t(= (< t1 s1) (not (>= t1 s1)))\tt1\ts1\n\
    \arith-elim-int-gt\t(= (> t1 s1) (>= t1 (+ s1 1)))\tt1\ts1\n\
    \arith-elim-int-lt\t(= (< t1 s1) (>= s1 (+ t1 1)))\tt1\ts1\n\
    \arith-elim-leq\t(= (<= t1 s1) (>= s1 t1))\tt1\ts1\n\
    \arith-leq-norm\t(= (<= t1 s1) (not (>= t1 (+ s1 1))))\tt1\ts1\n\
    \arith-geq-tighten\t(= (not (>= t1 s1)) (>= s1 (+ t1 1)))\tt1\ts1\n\
    \arith-geq-norm1-int\t(= (>= t1 s1) (>= (- t1 s1) 0))\tt1\ts1\n\
    \arith-geq-norm1-real\t(= (>= t1 s1) (>= (- t1 s1) 0/1))\tt1\ts1\n\
    \arith-eq-elim-real\t(= (= t1 s1) (and (>= t1 s1) (<= t1 s1)))\tt1\ts1\n\
    \arith-eq-elim-int\t(= (= t1 s1) (and (>= t1 s1) (<= t1 s1)))\tt1\ts1\n\
    \arith-to-int-elim-to-real\t(= (to_int (to_real x1)) x1)\tx1\n\
    \arith-mod-over-mod-1\t(= (mod_total (mod_total r1 c1) c1) (mod_total r1 \
    \c1))\tc1\tr1\n\
    \arith-mod-over-mod\t(= (mod_total (+ ts1 (mod_total r1 c1) ss1) c1) \
    \(mod_total (eo::list_singleton_elim + (+ ts1 r1 ss1)) c1))\tc1\t:ts1\tr1\
    \\t:ss1\n\
    \arith-mod-over-mod-mult\t(= (mod_total (* ts1 (mod_total r1 c1) ss1) c1) \
    \(mod_total (eo::list_singleton_elim * (* ts1 r1 ss1)) c1))\tc1\t:ts1\tr1\
    \\t:ss1\n\
    \arith-int-eq-conflict\t(= (= (to_real t1) c1) false)\tt1\tc1\n\
    \arith-int-geq-tighten\t(= (>= (to_real t1) c1) (>= t1 cc1))\tt1\tc1\
    \\tcc1\n\
    \arith-divisible-elim\t(= (divisible n1 t1) (= (mod_total t1 n1) 0))\tn1\
    \\tt1\n\
    \arith-abs-eq\t(= (= (abs x1) (abs y1)) (or (= x1 y1) (= x1 (- y1))))\tx1\
    \\ty1\n\
    \arith-abs-int-gt\t(= (> (abs x1) (abs y1)) (eo::define ((_let_1 (- y1))) \
    \(eo::define ((_let_2 (- x1))) (eo::define ((_let_3 (>= y1 0))) (ite (>= \
    \x1 0) (ite _let_3 (> x1 y1) (> x1 _let_1)) (ite _let_3 (> _let_2 y1) (> \
    \_let_2 _let_1)))))))\tx1\ty1\n\
    \arith-abs-real-gt\t(= (> (abs x1) (abs y1)) (eo::define ((_let_1 (- \
    \y1))) (eo::define ((_let_2 (- x1))) (eo::define ((_let_3 (>= y1 0/1))) \
    \(ite (>= x1 0/1) (ite _let_3 (> x1 y1) (> x1 _let_1)) (ite _let_3 (> \
    \_let_2 y1) (> _let_2 _let_1)))))))\tx1\ty1\n\
    \arith-geq-ite-lift\t(= (>= (ite C1 t1 s1) r1) (ite C1 (>= t1 r1) (>= s1 \
    \r1)))\tC1\tt1\ts1\tr1\n\
    \arith-leq-ite-lift\t(= (<= (ite C1 t1 s1) r1) (ite C1 (<= t1 r1) (<= s1 \
    \r1)))\tC1\tt1\ts1\tr1\n\
    \arith-min-lt1\t(= (<= (ite (< t1 s1) t1 s1) t1) true)\tt1\ts1\n\
    \arith-min-lt2\t(= (<= (ite (< t1 s1) t1 s1) s1) true)\tt1\ts1\n\
    \arith-max-geq1\t(= (>= (ite (>= t1 s1) t1 s1) t1) true)\tt1\ts1\n\
    \arith-max-geq2\t(= (>= (ite (>= t1 s1) t1 s1) s1) true)\tt1\ts1\n\
    \array-read-over-write\t(= (select (store t1 i1 e1) i1) e1)\tt1\ti1\te1\n\
    \array-read-over-write2\t(= (select (store t1 i1 e1) j1) (select t1 j1))\
    \\tt1\ti1\tj1\te1\n\
    \array-store-overwrite\t(= (store (store t1 i1 e1) i1 f1) (store t1 i1 \
    \f1))\tt1\ti1\te1\tf1\n\
    \array-store-self\t(= (store t1 i1 (select t1 i1)) t1)\tt1\ti1\n\
    \array-read-over-write-split\t(= (select (store t1 j1 e1) i1) (ite (= i1 \
    \j1) e1 (select t1 i1)))\tt1\ti1\te1\tj1\n\
    \array-store-swap\t(= (store (store t1 i1 e1) j1 f1) (store (store t1 j1 \
    \f1) i1 e1))\tt1\ti1\tj1\te1\tf1\n\
    \bool-double-not-elim\t(= (not (not t1)) t1)\tt1\n\
    \bool-not-true\t(= (not t1) true)\tt1\n\
    \bool-not-false\t(= (not t1) false)\tt1\n\
    \bool-eq-true\t(= (= t1 true) t1)\tt1\n\
    \bool-eq-false\t(= (= t1 false) (not t1))\tt1\n\
    \bool-eq-nrefl\t(= (= x1 (not x1)) false)\tx1\n\
    \bool-impl-false1\t(= (=> t1 false) (not t1))\tt1\n\
    \bool-impl-false2\t(= (=> false t1) true)\tt1\n\
    \bool-impl-true1\t(= (=> t1 true) true)\tt1\n\
    \bool-impl-true2\t(= (=> true t1) t1)\tt1\n\
    \bool-impl-elim\t(= (=> t1 s1) (or (not t1) s1))\tt1\ts1\n\
    \bool-dual-impl-eq\t(= (and (=> t1 s1) (=> s1 t1)) (= t1 s1))\tt1\ts1\n\
    \bool-and-conf\t(= (and xs1 w1 ys1 (not w1) zs1) false)\t:xs1\tw1\t:ys1\
    \\t:zs1\n\
    \bool-and-conf2\t(= (and xs1 (not w1) ys1 w1 zs1) false)\t:xs1\tw1\t:ys1\
    \\t:zs1\n\
    \bool-or-taut\t(= (or xs1 w1 ys1 (not w1) zs1) true)\t:xs1\tw1\t:ys1\
    \\t:zs1\n\
    \bool-or-taut2\t(= (or xs1 (not w1) ys1 w1 zs1) true)\t:xs1\tw1\t:ys1\
    \\t:zs1\n\
    \bool-or-de-morgan\t(= (not (or x1 y1 zs1)) (and (not x1) (not \
    \(eo::list_singleton_elim or (or y1 zs1)))))\tx1\ty1\t:zs1\n\
    \bool-implies-de-morgan\t(= (not (=> x1 y1)) (and x1 (not y1)))\tx1\ty1\n\
    \bool-and-de-morgan\t(= (not (and x1 y1 zs1)) (or (not x1) (not \
    \(eo::list_singleton_elim and (and y1 zs1)))))\tx1\ty1\t:zs1\n\
    \bool-or-and-distrib\t(= (or (and y1 y2 ys1) z1 zs1) (and (or y1 z1 zs1) \
    \(or (eo::list_singleton_elim and (and y2 ys1)) z1 zs1)))\ty1\ty2\t:ys1\
    \\tz1\t:zs1\n\
    \bool-implies-or-distrib\t(= (=> (or y1 y2 ys1) z1) (and (=> y1 z1) (=> \
    \(eo::list_singleton_elim or (or y2 ys1)) z1)))\ty1\ty2\t:ys1\tz1\n\
    \bool-xor-refl\t(= (xor x1 x1) false)\tx1\n\
    \bool-xor-nrefl\t(= (xor x1 (not x1)) true)\tx1\n\
    \bool-xor-false\t(= (xor x1 false) x1)\tx1\n\
    \bool-xor-true\t(= (xor x1 true) (not x1))\tx1\n\
    \bool-xor-comm\t(= (xor x1 y1) (xor y1 x1))\tx1\ty1\n\
    \bool-xor-elim\t(= (xor x1 y1) (= (not x1) y1))\tx1\ty1\n\
    \bool-not-xor-elim\t(= (not (xor x1 y1)) (= x1 y1))\tx1\ty1\n\
    \bool-not-eq-elim1\t(= (not (= x1 y1)) (= (not x1) y1))\tx1\ty1\n\
    \bool-not-eq-elim2\t(= (not (= x1 y1)) (= x1 (not y1)))\tx1\ty1\n\
    \ite-neg-branch\t(= (ite c1 x1 y1) (= c1 x1))\tc1\tx1\ty1\n\
    \ite-then-true\t(= (ite c1 true x1) (or c1 x1))\tc1\tx1\n\
    \ite-else-false\t(= (ite c1 x1 false) (and c1 x1))\tc1\tx1\n\
    \ite-then-false\t(= (ite c1 false x1) (and (not c1) x1))\tc1\tx1\n\
    \ite-else-true\t(= (ite c1 x1 true) (or (not c1) x1))\tc1\tx1\n\
    \ite-then-lookahead-self\t(= (ite c1 c1 x1) (ite c1 true x1))\tc1\tx1\n\
    \ite-else-lookahead-self\t(= (ite c1 x1 c1) (ite c1 x1 false))\tc1\tx1\n\
    \ite-then-lookahead-not-self\t(= (ite c1 (not c1) x1) (ite c1 false x1))\
    \\tc1\tx1\n\
    \ite-else-lookahead-not-self\t(= (ite c1 x1 (not c1)) (ite c1 x1 true))\
    \\tc1\tx1\n\
    \ite-expand\t(= (ite c1 x1 y1) (and (or (not c1) x1) (or c1 y1)))\tc1\tx1\
    \\ty1\n\
    \bool-not-ite-elim\t(= (not (ite c1 x1 y1)) (ite c1 (not x1) (not y1)))\
    \\tc1\tx1\ty1\n\
    \ite-true-cond\t(= (ite true x1 y1) x1)\tx1\ty1\n\
    \ite-false-cond\t(= (ite false x1 y1) y1)\tx1\ty1\n\
    \ite-not-cond\t(= (ite (not c1) x1 y1) (ite c1 y1 x1))\tc1\tx1\ty1\n\
    \ite-eq-branch\t(= (ite c1 x1 x1) x1)\tc1\tx1\n\
    \ite-then-lookahead\t(= (ite c1 (ite c1 x1 y1) z1) (ite c1 x1 z1))\tc1\tx1\
    \\ty1\tz1\n\
    \ite-else-lookahead\t(= (ite c1 x1 (ite c1 y1 z1)) (ite c1 x1 z1))\tc1\tx1\
    \\ty1\tz1\n\
    \ite-then-neg-lookahead\t(= (ite c1 (ite (not c1) x1 y1) z1) (ite c1 y1 \
    \z1))\tc1\tx1\ty1\tz1\n\
    \ite-else-neg-lookahead\t(= (ite c1 x1 (ite (not c1) y1 z1)) (ite c1 x1 \
    \y1))\tc1\tx1\ty1\tz1\n\
    \bv-concat-extract-merge\t(= (concat xs1 (extract k1 j2 s1) (extract j1 \
    \i1 s1) ys1) (eo::list_singleton_elim concat (concat xs1 (extract k1 i1 \
    \s1) ys1)))\t:xs1\ts1\t:ys1\ti1\tj1\tj2\tk1\n\
    \bv-extract-extract\t(= (extract l1 k1 (extract j1 i1 x1)) (extract ll1 \
    \kk1 x1))\tx1\ti1\tj1\tk1\tl1\tll1\tkk1\n\
    \bv-extract-whole\t(= (extract n1 0 x1) x1)\tx1\tn1\n\
    \bv-extract-concat-1\t(= (extract j1 i1 (concat xs1 y1 x1)) (extract j1 \
    \i1 x1))\tx1\t:xs1\ty1\ti1\tj1\n\
    \bv-extract-concat-2\t(= (extract j1 i1 (concat xs1 y1 x1)) (concat \
    \(extract u1 0 (eo::list_singleton_elim concat (concat xs1 y1))) (extract \
    \u2 i1 x1)))\tx1\t:xs1\ty1\ti1\tj1\tu1\tu2\n\
    \bv-extract-concat-3\t(= (extract j1 i1 (concat xs1 y1 x1)) (extract u1 \
    \l1 (eo::list_singleton_elim concat (concat xs1 y1))))\tx1\ty1\t:xs1\ti1\
    \\tj1\tu1\tl1\n\
    \bv-extract-concat-4\t(= (extract j1 i1 (concat x1 xs1 y1)) (extract j1 \
    \i1 (eo::list_singleton_elim concat (concat xs1 y1))))\tx1\ty1\t:xs1\ti1\
    \\tj1\n\
    \bv-eq-extract-elim1\t(= (= (extract j1 i1 x1) y1) (= x1 (concat (extract \
    \wm1 jp1 x1) y1 (extract im1 0 x1))))\tx1\ty1\ti1\tj1\twm1\tjp1\tim1\n\
    \bv-eq-extract-elim2\t(= (= (extract j1 0 x1) y1) (= x1 (concat (extract \
    \wm1 jp1 x1) y1)))\tx1\ty1\tj1\twm1\tjp1\n\
    \bv-eq-extract-elim3\t(= (= (extract j1 i1 x1) y1) (= x1 (concat y1 \
    \(extract im1 0 x1))))\tx1\ty1\ti1\tj1\tim1\n\
    \bv-extract-not\t(= (extract j1 i1 (bvnot x1)) (bvnot (extract j1 i1 x1)))\
    \\tx1\ti1\tj1\n\
    \bv-extract-sign-extend-1\t(= (extract high1 low1 (sign_extend k1 x1)) \
    \(extract high1 low1 x1))\tx1\tlow1\thigh1\tk1\n\
    \bv-extract-sign-extend-2\t(= (extract high1 low1 (sign_extend k1 x1)) \
    \(sign_extend sn1 (extract nm1 low1 x1)))\tx1\tlow1\thigh1\tk1\tnm1\tsn1\n\
    \bv-extract-sign-extend-3\t(= (extract high1 low1 (sign_extend k1 x1)) \
    \(repeat rn1 (extract nm1 nm1 x1)))\tx1\tlow1\thigh1\tk1\trn1\tnm1\n\
    \bv-not-xor\t(= (bvnot (bvxor x1 x2 xs1)) (bvxor (bvnot x1) x2 xs1))\tx1\
    \\tx2\t:xs1\n\
    \bv-and-simplify-1\t(= (bvand xs1 (bvnot x1) ys1 x1 zs1) (@bv 0 w1))\t:xs1\
    \\t:ys1\t:zs1\tx1\tw1\n\
    \bv-and-simplify-2\t(= (bvand xs1 x1 ys1 (bvnot x1) zs1) (@bv 0 w1))\t:xs1\
    \\t:ys1\t:zs1\tx1\tw1\n\
    \bv-or-simplify-1\t(= (bvor xs1 (bvnot x1) ys1 x1 zs1) (bvnot (@bv 0 w1)))\
    \\t:xs1\t:ys1\t:zs1\tx1\tw1\n\
    \bv-or-simplify-2\t(= (bvor xs1 x1 ys1 (bvnot x1) zs1) (bvnot (@bv 0 w1)))\
    \\t:xs1\t:ys1\t:zs1\tx1\tw1\n\
    \bv-xor-simplify-1\t(= (bvxor xs1 x1 ys1 x1 zs1) (eo::list_singleton_elim \
    \bvxor (bvxor xs1 ys1 zs1)))\t:xs1\t:ys1\t:zs1\tx1\n\
    \bv-xor-simplify-2\t(= (bvxor xs1 x1 ys1 (bvnot x1) zs1) (bvnot \
    \(eo::list_singleton_elim bvxor (bvxor xs1 ys1 zs1))))\t:xs1\t:ys1\t:zs1\
    \\tx1\n\
    \bv-xor-simplify-3\t(= (bvxor xs1 (bvnot x1) ys1 x1 zs1) (bvnot \
    \(eo::list_singleton_elim bvxor (bvxor xs1 ys1 zs1))))\t:xs1\t:ys1\t:zs1\
    \\tx1\n\
    \bv-ult-add-one\t(= (bvult x1 (bvadd ys1 c1 zs1)) (eo::define ((_let_1 \
    \(eo::list_singleton_elim bvadd (bvadd ys1 zs1)))) (and (not (= _let_1 \
    \(bvnot (@bv 0 w1)))) (not (bvult _let_1 x1)))))\tx1\t:ys1\t:zs1\tc1\tw1\n\
    \bv-mult-slt-mult-1\t(= (eo::define ((_let_1 (sign_extend m1 a1))) (bvslt \
    \(bvmul (sign_extend n1 y1) _let_1) (bvmul (sign_extend n1 x1) _let_1))) \
    \(eo::define ((_let_1 (@bv 0 an1))) (and (not (= (bvsub y1 x1) (@bv 0 \
    \tn1))) (not (= a1 _let_1)) (= (bvslt y1 x1) (bvsgt a1 _let_1)))))\tx1\ty1\
    \\ta1\tn1\tm1\ttn1\tan1\n\
    \bv-mult-slt-mult-2\t(= (eo::define ((_let_1 (sign_extend m1 a1))) (bvslt \
    \(bvmul (zero_extend n1 y1) _let_1) (bvmul (zero_extend n1 x1) _let_1))) \
    \(eo::define ((_let_1 (@bv 0 an1))) (and (not (= (bvsub y1 x1) (@bv 0 \
    \tn1))) (not (= a1 _let_1)) (= (bvult y1 x1) (bvsgt a1 _let_1)))))\tx1\ty1\
    \\ta1\tn1\tm1\ttn1\tan1\n\
    \bv-commutative-xor\t(= (bvxor x1 y1) (bvxor y1 x1))\tx1\ty1\n\
    \bv-commutative-comp\t(= (bvcomp x1 y1) (bvcomp y1 x1))\tx1\ty1\n\
    \bv-zero-extend-eliminate-0\t(= (zero_extend 0 x1) x1)\tx1\n\
    \bv-sign-extend-eliminate-0\t(= (sign_extend 0 x1) x1)\tx1\n\
    \bv-not-neq\t(= (= x1 (bvnot x1)) false)\tx1\n\
    \bv-ult-ones\t(= (bvult x1 (@bv n1 w1)) (distinct x1 (@bv n1 w1)))\tx1\tn1\
    \\tw1\n\
    \bv-concat-merge-const\t(= (concat xs1 (@bv n1 w1) (@bv n2 w2) zs1) \
    \(eo::define ((_let_1 (int.pow2 w2))) (eo::list_singleton_elim concat \
    \(concat xs1 (@bv (+ (* n1 _let_1) (mod n2 _let_1)) ww1) zs1))))\t:xs1\tn1\
    \\tw1\tn2\tw2\tww1\t:zs1\n\
    \bv-commutative-add\t(= (bvadd x1 y1) (bvadd y1 x1))\tx1\ty1\n\
    \bv-sub-eliminate\t(= (bvsub x1 y1) (bvadd x1 (bvneg y1)))\tx1\ty1\n\
    \bv-ite-width-one\t(= (eo::define ((_let_1 (@bv 1 1))) (ite (= x1 _let_1) \
    \_let_1 (@bv 0 1))) x1)\tx1\n\
    \bv-ite-width-one-not\t(= (eo::define ((_let_1 (@bv 0 1))) (ite (= x1 \
    \_let_1) (@bv 1 1) _let_1)) (bvnot x1))\tx1\n\
    \bv-eq-xor-solve\t(= (= (= (bvxor x1 y1) z1) (= x1 (bvxor z1 y1))) true)\
    \\tx1\ty1\tz1\n\
    \bv-eq-not-solve\t(= (= (= (bvnot x1) y1) (= x1 (bvnot y1))) true)\tx1\
    \\ty1\n\
    \bv-ugt-eliminate\t(= (bvugt x1 y1) (bvult y1 x1))\tx1\ty1\n\
    \bv-uge-eliminate\t(= (bvuge x1 y1) (bvule y1 x1))\tx1\ty1\n\
    \bv-sgt-eliminate\t(= (bvsgt x1 y1) (bvslt y1 x1))\tx1\ty1\n\
    \bv-sge-eliminate\t(= (bvsge x1 y1) (bvsle y1 x1))\tx1\ty1\n\
    \bv-sle-eliminate\t(= (bvsle x1 y1) (not (bvslt y1 x1)))\tx1\ty1\n\
    \bv-redor-eliminate\t(= (bvredor x1) (bvnot (bvcomp x1 (@bv 0 w1))))\tx1\
    \\tw1\n\
    \bv-redand-eliminate\t(= (bvredand x1) (bvcomp x1 (bvnot (@bv 0 w1))))\tx1\
    \\tw1\n\
    \bv-ule-eliminate\t(= (bvule x1 y1) (not (bvult y1 x1)))\tx1\ty1\n\
    \bv-comp-eliminate\t(= (bvcomp x1 y1) (ite (= x1 y1) (@bv 1 1) (@bv 0 1)))\
    \\tx1\ty1\n\
    \bv-rotate-left-eliminate-1\t(= (rotate_left amount1 x1) (concat (extract \
    \u1 0 x1) (extract u2 l1 x1)))\tx1\tamount1\tu1\tu2\tl1\n\
    \bv-rotate-left-eliminate-2\t(= (rotate_left amount1 x1) x1)\tx1\
    \\tamount1\n\
    \bv-rotate-right-eliminate-1\t(= (rotate_right amount1 x1) (concat \
    \(extract u1 0 x1) (extract u2 l1 x1)))\tx1\tamount1\tu1\tu2\tl1\n\
    \bv-rotate-right-eliminate-2\t(= (rotate_right amount1 x1) x1)\tx1\
    \\tamount1\n\
    \bv-nand-eliminate\t(= (bvnand x1 y1) (bvnot (bvand x1 y1)))\tx1\ty1\n\
    \bv-nor-eliminate\t(= (bvnor x1 y1) (bvnot (bvor x1 y1)))\tx1\ty1\n\
    \bv-xnor-eliminate\t(= (bvxnor x1 y1) (bvnot (bvxor x1 y1)))\tx1\ty1\n\
    \bv-sdiv-eliminate\t(= (bvsdiv x1 y1) (eo::define ((_let_1 (@bv 1 1))) \
    \(eo::define ((_let_2 (= (extract nm1 nm1 y1) _let_1))) (eo::define \
    \((_let_3 (= (extract nm1 nm1 x1) _let_1))) (eo::define ((_let_4 (bvudiv \
    \(ite _let_3 (bvneg x1) x1) (ite _let_2 (bvneg y1) y1)))) (ite (xor \
    \_let_3 _let_2) (bvneg _let_4) _let_4))))))\tx1\ty1\tnm1\n\
    \bv-zero-extend-eliminate\t(= (zero_extend n1 x1) (concat (@bv 0 n1) x1))\
    \\tx1\tn1\n\
    \bv-uaddo-eliminate\t(= (bvuaddo x1 y1) (eo::define ((_let_1 (@bv 0 1))) \
    \(= (extract w1 w1 (bvadd (concat _let_1 x1) (concat _let_1 y1))) (@bv 1 \
    \1))))\tx1\ty1\tw1\n\
    \bv-saddo-eliminate\t(= (bvsaddo x1 y1) (eo::define ((_let_1 (@bv 1 1))) \
    \(eo::define ((_let_2 (extract wm1 wm1 (bvadd x1 y1)))) (eo::define \
    \((_let_3 (@bv 0 1))) (eo::define ((_let_4 (extract wm1 wm1 y1))) \
    \(eo::define ((_let_5 (extract wm1 wm1 x1))) (or (and (and (= _let_5 \
    \_let_1) (= _let_4 _let_1)) (= _let_2 _let_3)) (and (and (= _let_5 \
    \_let_3) (= _let_4 _let_3)) (= _let_2 _let_1)))))))))\tx1\ty1\twm1\n\
    \bv-sdivo-eliminate\t(= (bvsdivo x1 y1) (and (= x1 (concat (@bv 1 1) (@bv \
    \0 wm1))) (= y1 (bvnot (@bv 0 w1)))))\tx1\ty1\tw1\twm1\n\
    \bv-smod-eliminate\t(= (bvsmod x1 y1) (eo::define ((_let_1 (@bv 0 1))) \
    \(eo::define ((_let_2 (extract wm1 wm1 y1))) (eo::define ((_let_3 (= \
    \_let_2 _let_1))) (eo::define ((_let_4 (extract wm1 wm1 x1))) (eo::define \
    \((_let_5 (= _let_4 _let_1))) (eo::define ((_let_6 (bvurem (ite _let_5 x1 \
    \(bvneg x1)) (ite _let_3 y1 (bvneg y1))))) (eo::define ((_let_7 (bvneg \
    \_let_6))) (eo::define ((_let_8 (@bv 1 1))) (ite (= _let_6 (@bv 0 w1)) \
    \_let_6 (ite (and _let_5 _let_3) _let_6 (ite (and (= _let_4 _let_8) \
    \_let_3) (bvadd _let_7 y1) (ite (and _let_5 (= _let_2 _let_8)) (bvadd \
    \_let_6 y1) _let_7)))))))))))))\tx1\ty1\tw1\twm1\n\
    \bv-srem-eliminate\t(= (bvsrem x1 y1) (eo::define ((_let_1 (@bv 1 1))) \
    \(eo::define ((_let_2 (= (extract nm1 nm1 x1) _let_1))) (eo::define \
    \((_let_3 (bvurem (ite _let_2 (bvneg x1) x1) (ite (= (extract nm1 nm1 y1) \
    \_let_1) (bvneg y1) y1)))) (ite _let_2 (bvneg _let_3) _let_3)))))\tx1\ty1\
    \\tnm1\n\
    \bv-usubo-eliminate\t(= (bvusubo x1 y1) (= (extract n1 n1 (bvsub \
    \(zero_extend 1 x1) (zero_extend 1 y1))) (@bv 1 1)))\tx1\ty1\tn1\n\
    \bv-ssubo-eliminate\t(= (bvssubo x1 y1) (eo::define ((_let_1 (@bv 1 1))) \
    \(eo::define ((_let_2 (extract nm1 nm1 (bvsub x1 y1)))) (eo::define \
    \((_let_3 (extract nm1 nm1 y1))) (eo::define ((_let_4 (@bv 0 1))) \
    \(eo::define ((_let_5 (extract nm1 nm1 x1))) (or (and (and (= _let_5 \
    \_let_1) (= _let_3 _let_4)) (= _let_2 _let_4)) (and (and (= _let_5 \
    \_let_4) (= _let_3 _let_1)) (= _let_2 _let_1)))))))))\tx1\ty1\tnm1\n\
    \bv-nego-eliminate\t(= (bvnego x1) (= x1 (concat (@bv 1 1) (@bv 0 n1))))\
    \\tx1\tn1\n\
    \bv-ite-equal-children\t(= (bvite c1 x1 x1) x1)\tc1\tx1\n\
    \bv-ite-const-children-1\t(= (bvite c1 (@bv 0 1) (@bv 1 1)) (bvnot c1))\
    \\tc1\n\
    \bv-ite-const-children-2\t(= (bvite c1 (@bv 1 1) (@bv 0 1)) c1)\tc1\n\
    \bv-ite-equal-cond-1\t(= (bvite c1 (bvite c1 t1 e1) e2) (bvite c1 t1 e2))\
    \\tc1\tt1\te1\te2\n\
    \bv-ite-equal-cond-2\t(= (bvite c1 t1 (bvite c1 t2 e1)) (bvite c1 t1 e1))\
    \\tc1\tt1\tt2\te1\n\
    \bv-ite-equal-cond-3\t(= (bvite c1 (bvite c1 t1 e1) (bvite c1 t2 e2)) \
    \(bvite c1 t1 e2))\tc1\tt1\te1\tt2\te2\n\
    \bv-ite-merge-then-if\t(= (bvite c1 (bvite c2 t1 e1) t1) (bvite (bvand c1 \
    \(bvnot c2)) e1 t1))\tc1\tc2\tt1\te1\n\
    \bv-ite-merge-else-if\t(= (bvite c1 (bvite c2 t1 e1) e1) (bvite (bvand c1 \
    \c2) t1 e1))\tc1\tc2\tt1\te1\n\
    \bv-ite-merge-then-else\t(= (bvite c1 t1 (bvite c2 t1 e1)) (bvite (bvand \
    \(bvnot c1) (bvnot c2)) e1 t1))\tc1\tc2\tt1\te1\n\
    \bv-ite-merge-else-else\t(= (bvite c1 t2 (bvite c2 t1 t2)) (bvite (bvand \
    \(bvnot c1) c2) t1 t2))\tc1\tc2\tt1\tt2\n\
    \bv-shl-by-const-0\t(= (bvshl x1 (@bv 0 sz1)) x1)\tx1\tsz1\n\
    \bv-shl-by-const-1\t(= (bvshl x1 (@bv amount1 sz1)) (concat (extract en1 \
    \0 x1) (@bv 0 amount1)))\tx1\tamount1\tsz1\ten1\n\
    \bv-shl-by-const-2\t(= (bvshl x1 (@bv amount1 sz1)) (@bv 0 w1))\tx1\
    \\tamount1\tsz1\tw1\n\
    \bv-lshr-by-const-0\t(= (bvlshr x1 (@bv 0 sz1)) x1)\tx1\tsz1\n\
    \bv-lshr-by-const-1\t(= (bvlshr x1 (@bv amount1 sz1)) (concat (@bv 0 \
    \amount1) (extract nm1 amount1 x1)))\tx1\tamount1\tsz1\tnm1\n\
    \bv-lshr-by-const-2\t(= (bvlshr x1 (@bv amount1 sz1)) (@bv 0 sz1))\tx1\
    \\tamount1\tsz1\n\
    \bv-ashr-by-const-0\t(= (bvashr x1 (@bv 0 sz1)) x1)\tx1\tsz1\n\
    \bv-ashr-by-const-1\t(= (bvashr x1 (@bv amount1 sz1)) (concat (repeat \
    \amount1 (extract nm1 nm1 x1)) (extract nm1 amount1 x1)))\tx1\tamount1\
    \\tsz1\tnm1\n\
    \bv-ashr-by-const-2\t(= (bvashr x1 (@bv amount1 sz1)) (repeat rn1 \
    \(extract nm1 nm1 x1)))\tx1\tamount1\tsz1\tnm1\trn1\n\
    \bv-and-concat-pullup\t(= (bvand xs1 (concat ys1 z1 y1) ws1) (eo::define \
    \((_let_1 (eo::list_singleton_elim bvand (bvand xs1 ws1)))) (concat \
    \(bvand (extract nxm1 ny1 _let_1) (eo::list_singleton_elim concat (concat \
    \ys1 z1))) (bvand (extract nym1 0 _let_1) y1))))\t:xs1\t:ws1\ty1\tz1\t:ys1\
    \\tnxm1\tny1\tnym1\n\
    \bv-or-concat-pullup\t(= (bvor xs1 (concat ys1 z1 y1) ws1) (eo::define \
    \((_let_1 (eo::list_singleton_elim bvor (bvor xs1 ws1)))) (concat (bvor \
    \(extract nxm1 ny1 _let_1) (eo::list_singleton_elim concat (concat ys1 \
    \z1))) (bvor (extract nym1 0 _let_1) y1))))\t:xs1\t:ws1\ty1\tz1\t:ys1\
    \\tnxm1\tny1\tnym1\n\
    \bv-xor-concat-pullup\t(= (bvxor xs1 (concat ys1 z1 y1) ws1) (eo::define \
    \((_let_1 (eo::list_singleton_elim bvxor (bvxor xs1 ws1)))) (concat \
    \(bvxor (extract nxm1 ny1 _let_1) (eo::list_singleton_elim concat (concat \
    \ys1 z1))) (bvxor (extract nym1 0 _let_1) y1))))\t:xs1\t:ws1\ty1\tz1\t:ys1\
    \\tnxm1\tny1\tnym1\n\
    \bv-and-concat-pullup2\t(= (bvand xs1 (concat z1 y1 ys1) ws1) (eo::define \
    \((_let_1 (eo::list_singleton_elim bvand (bvand xs1 ws1)))) (concat \
    \(bvand (extract nxm1 ny1 _let_1) z1) (bvand (extract nym1 0 _let_1) \
    \(eo::list_singleton_elim concat (concat y1 ys1))))))\t:xs1\t:ws1\ty1\tz1\
    \\t:ys1\tnxm1\tny1\tnym1\n\
    \bv-or-concat-pullup2\t(= (bvor xs1 (concat z1 y1 ys1) ws1) (eo::define \
    \((_let_1 (eo::list_singleton_elim bvor (bvor xs1 ws1)))) (concat (bvor \
    \(extract nxm1 ny1 _let_1) z1) (bvor (extract nym1 0 _let_1) \
    \(eo::list_singleton_elim concat (concat y1 ys1))))))\t:xs1\t:ws1\ty1\tz1\
    \\t:ys1\tnxm1\tny1\tnym1\n\
    \bv-xor-concat-pullup2\t(= (bvxor xs1 (concat z1 y1 ys1) ws1) (eo::define \
    \((_let_1 (eo::list_singleton_elim bvxor (bvxor xs1 ws1)))) (concat \
    \(bvxor (extract nxm1 ny1 _let_1) z1) (bvxor (extract nym1 0 _let_1) \
    \(eo::list_singleton_elim concat (concat y1 ys1))))))\t:xs1\t:ws1\ty1\tz1\
    \\t:ys1\tnxm1\tny1\tnym1\n\
    \bv-and-concat-pullup3\t(= (bvand xs1 (concat z1 y1 u1) ws1) (eo::define \
    \((_let_1 (eo::list_singleton_elim bvand (bvand xs1 ws1)))) (concat \
    \(bvand (extract nxm1 nyu1 _let_1) z1) (bvand (extract nyum1 nu1 _let_1) \
    \y1) (bvand (extract num1 0 _let_1) u1))))\t:xs1\t:ws1\ty1\tz1\tu1\tnxm1\
    \\tnyu1\tnyum1\tnu1\tnum1\n\
    \bv-or-concat-pullup3\t(= (bvor xs1 (concat z1 y1 u1) ws1) (eo::define \
    \((_let_1 (eo::list_singleton_elim bvor (bvor xs1 ws1)))) (concat (bvor \
    \(extract nxm1 nyu1 _let_1) z1) (bvor (extract nyum1 nu1 _let_1) y1) \
    \(bvor (extract num1 0 _let_1) u1))))\t:xs1\t:ws1\ty1\tz1\tu1\tnxm1\tnyu1\
    \\tnyum1\tnu1\tnum1\n\
    \bv-xor-concat-pullup3\t(= (bvxor xs1 (concat z1 y1 u1) ws1) (eo::define \
    \((_let_1 (eo::list_singleton_elim bvxor (bvxor xs1 ws1)))) (concat \
    \(bvxor (extract nxm1 nyu1 _let_1) z1) (bvxor (extract nyum1 nu1 _let_1) \
    \y1) (bvxor (extract num1 0 _let_1) u1))))\t:xs1\t:ws1\ty1\tz1\tu1\tnxm1\
    \\tnyu1\tnyum1\tnu1\tnum1\n\
    \bv-xor-duplicate\t(= (bvxor x1 x1) (@bv 0 w1))\tx1\tw1\n\
    \bv-xor-ones\t(= (bvxor xs1 (@bv n1 w1) zs1) (bvnot \
    \(eo::list_singleton_elim bvxor (bvxor xs1 zs1))))\t:xs1\t:zs1\tn1\tw1\n\
    \bv-xor-not\t(= (bvxor (bvnot x1) (bvnot y1)) (bvxor x1 y1))\tx1\ty1\n\
    \bv-not-idemp\t(= (bvnot (bvnot x1)) x1)\tx1\n\
    \bv-ult-zero-1\t(= (bvult (@bv 0 n1) x1) (not (= x1 (@bv 0 n1))))\tx1\
    \\tn1\n\
    \bv-ult-zero-2\t(= (bvult x1 (@bv 0 n1)) false)\tx1\tn1\n\
    \bv-ult-self\t(= (bvult x1 x1) false)\tx1\n\
    \bv-lt-self\t(= (bvslt x1 x1) false)\tx1\n\
    \bv-ule-self\t(= (bvule x1 x1) true)\tx1\n\
    \bv-ule-zero\t(= (bvule x1 (@bv 0 n1)) (= x1 (@bv 0 n1)))\tx1\tn1\n\
    \bv-zero-ule\t(= (bvule (@bv 0 n1) x1) true)\tx1\tn1\n\
    \bv-sle-self\t(= (bvsle x1 x1) true)\tx1\n\
    \bv-ule-max\t(= (bvule x1 (@bv n1 w1)) true)\tx1\tn1\tw1\n\
    \bv-not-ult\t(= (not (bvult x1 y1)) (bvule y1 x1))\tx1\ty1\n\
    \bv-mult-pow2-1\t(= (bvmul xs1 z1 (@bv n1 size1) ys1) (concat (extract u1 \
    \0 (eo::list_singleton_elim bvmul (bvmul xs1 z1 ys1))) (@bv 0 exponent1)))\
    \\t:xs1\t:ys1\tz1\tsize1\tn1\texponent1\tu1\n\
    \bv-mult-pow2-2\t(= (bvmul xs1 z1 (@bv n1 size1) ys1) (concat (extract u1 \
    \0 (bvneg (eo::list_singleton_elim bvmul (bvmul xs1 z1 ys1)))) (@bv 0 \
    \exponent1)))\t:xs1\t:ys1\tz1\tsize1\tn1\texponent1\tu1\n\
    \bv-mult-pow2-2b\t(= (bvmul z1 (@bv n1 size1)) (concat (extract u1 0 \
    \(bvneg z1)) (@bv 0 exponent1)))\tz1\tsize1\tn1\texponent1\tu1\n\
    \bv-extract-mult-leading-bit\t(= (extract high1 low1 (bvmul (concat (@bv \
    \x1i1 x1in1) x1) (concat (@bv y1i1 y1in1) y1))) (@bv 0 w1))\thigh1\tlow1\
    \\tx1i1\tx1in1\tx1\ty1i1\ty1in1\ty1\tw1\n\
    \bv-udiv-pow2-not-one\t(= (bvudiv x1 (@bv v1 n1)) (concat (@bv 0 power1) \
    \(extract nm1 power1 x1)))\tx1\tv1\tn1\tpower1\tnm1\n\
    \bv-udiv-zero\t(= (bvudiv x1 (@bv 0 n1)) (bvnot (@bv 0 n1)))\tx1\tn1\n\
    \bv-udiv-one\t(= (bvudiv x1 (@bv 1 n1)) x1)\tx1\tn1\n\
    \bv-urem-pow2-not-one\t(= (bvurem x1 (@bv v1 n1)) (concat (@bv 0 nmp1) \
    \(extract pm1 0 x1)))\tx1\tv1\tn1\tnmp1\tpm1\n\
    \bv-urem-one\t(= (bvurem x1 (@bv 1 n1)) (@bv 0 n1))\tx1\tn1\n\
    \bv-urem-self\t(= (bvurem x1 x1) (@bv 0 w1))\tx1\tw1\n\
    \bv-shl-zero\t(= (bvshl (@bv 0 n1) a1) (@bv 0 n1))\ta1\tn1\n\
    \bv-lshr-zero\t(= (bvlshr (@bv 0 n1) a1) (@bv 0 n1))\ta1\tn1\n\
    \bv-ashr-zero\t(= (bvashr (@bv 0 n1) a1) (@bv 0 n1))\ta1\tn1\n\
    \bv-ugt-urem\t(= (bvugt (bvurem y1 x1) x1) (eo::define ((_let_1 (@bv 0 \
    \w1))) (and (= x1 _let_1) (bvugt y1 _let_1))))\ty1\tx1\tw1\n\
    \bv-ult-one\t(= (bvult x1 (@bv 1 n1)) (= x1 (@bv 0 n1)))\tx1\tn1\n\
    \bv-merge-sign-extend-1\t(= (sign_extend i1 (sign_extend j1 x1)) \
    \(sign_extend k1 x1))\tx1\ti1\tj1\tk1\n\
    \bv-merge-sign-extend-2\t(= (sign_extend i1 (zero_extend j1 x1)) \
    \(zero_extend k1 x1))\tx1\ti1\tj1\tk1\n\
    \bv-sign-extend-eq-const-1\t(= (= (sign_extend m1 x1) (@bv c1 nm1)) \
    \(eo::define ((_let_1 (@bv c1 nm1))) (eo::define ((_let_2 (@bv 0 mp1))) \
    \(eo::define ((_let_3 (extract nmm1 nm2 _let_1))) (and (or (= _let_3 \
    \_let_2) (= _let_3 (bvnot _let_2))) (= x1 (extract nm2 0 _let_1)))))))\tx1\
    \\tm1\tc1\tnm1\tmp1\tnm2\tnmm1\n\
    \bv-sign-extend-eq-const-2\t(= (= (@bv c1 nm1) (sign_extend m1 x1)) \
    \(eo::define ((_let_1 (@bv c1 nm1))) (eo::define ((_let_2 (@bv 0 mp1))) \
    \(eo::define ((_let_3 (extract nmm1 nm2 _let_1))) (and (or (= _let_3 \
    \_let_2) (= _let_3 (bvnot _let_2))) (= x1 (extract nm2 0 _let_1)))))))\tx1\
    \\tm1\tc1\tnm1\tmp1\tnm2\tnmm1\n\
    \bv-zero-extend-eq-const-1\t(= (= (zero_extend m1 x1) (@bv c1 nm1)) \
    \(eo::define ((_let_1 (@bv c1 nm1))) (and (= (extract nmm1 nm2 _let_1) \
    \(@bv 0 m1)) (= x1 (extract nm2 0 _let_1)))))\tx1\tm1\tc1\tnm1\tnm2\
    \\tnmm1\n\
    \bv-zero-extend-eq-const-2\t(= (= (@bv c1 nm1) (zero_extend m1 x1)) \
    \(eo::define ((_let_1 (@bv c1 nm1))) (and (= (extract nmm1 nm2 _let_1) \
    \(@bv 0 m1)) (= x1 (extract nm2 0 _let_1)))))\tx1\tm1\tc1\tnm1\tnm2\
    \\tnmm1\n\
    \bv-zero-extend-ult-const-1\t(= (bvult (zero_extend m1 x1) (@bv c1 nm1)) \
    \(bvult x1 (extract nm2 0 (@bv c1 nm1))))\tx1\tm1\tc1\tnm1\tnm2\n\
    \bv-zero-extend-ult-const-2\t(= (bvult (@bv c1 nm1) (zero_extend m1 x1)) \
    \(bvult (extract nm2 0 (@bv c1 nm1)) x1))\tx1\tm1\tc1\tnm1\tnm2\n\
    \bv-sign-extend-ult-const-1\t(= (bvult (sign_extend m1 x1) (@bv c1 nm1)) \
    \(bvult x1 (extract nm2 0 (@bv c1 nm1))))\tx1\tm1\tc1\tnm1\tnm2\n\
    \bv-sign-extend-ult-const-2\t(= (bvult (sign_extend m1 x1) (@bv c1 nm1)) \
    \(= (extract nm2 nm2 x1) (@bv 0 1)))\tx1\tm1\tc1\tnm1\tnm2\n\
    \bv-sign-extend-ult-const-3\t(= (bvult (@bv c1 nm1) (sign_extend m1 x1)) \
    \(bvult (extract nm2 0 (@bv c1 nm1)) x1))\tx1\tm1\tc1\tnm1\tnm2\n\
    \bv-sign-extend-ult-const-4\t(= (bvult (@bv c1 nm1) (sign_extend m1 x1)) \
    \(= (extract nm2 nm2 x1) (@bv 1 1)))\tx1\tm1\tc1\tnm1\tnm2\n\
    \sets-eq-singleton-emp\t(= (= x1 (set.singleton y1)) false)\tx1\ty1\t(Set \
    \@T0)\n\
    \sets-member-singleton\t(= (set.member x1 (set.singleton y1)) (= x1 y1))\
    \\tx1\ty1\n\
    \sets-member-emp\t(= (set.member x1 y1) false)\tx1\ty1\t(Set @T1)\n\
    \sets-subset-elim\t(= (set.subset x1 y1) (= (set.union x1 y1) y1))\tx1\
    \\ty1\n\
    \sets-union-comm\t(= (set.union x1 y1) (set.union y1 x1))\tx1\ty1\n\
    \sets-inter-comm\t(= (set.inter x1 y1) (set.inter y1 x1))\tx1\ty1\n\
    \sets-inter-emp1\t(= (set.inter x1 y1) x1)\tx1\ty1\t(Set @T0)\n\
    \sets-inter-emp2\t(= (set.inter x1 y1) y1)\tx1\ty1\t(Set @T1)\n\
    \sets-minus-emp1\t(= (set.minus x1 y1) x1)\tx1\ty1\t(Set @T0)\n\
    \sets-minus-emp2\t(= (set.minus x1 y1) x1)\tx1\ty1\t(Set @T1)\n\
    \sets-union-emp1\t(= (set.union x1 y1) y1)\tx1\ty1\t(Set @T0)\n\
    \sets-union-emp2\t(= (set.union x1 y1) x1)\tx1\ty1\t(Set @T1)\n\
    \sets-inter-member\t(= (set.member x1 (set.inter y1 z1)) (and (set.member \
    \x1 y1) (set.member x1 z1)))\tx1\ty1\tz1\n\
    \sets-minus-member\t(= (set.member x1 (set.minus y1 z1)) (and (set.member \
    \x1 y1) (not (set.member x1 z1))))\tx1\ty1\tz1\n\
    \sets-union-member\t(= (set.member x1 (set.union y1 z1)) (or (set.member \
    \x1 y1) (set.member x1 z1)))\tx1\ty1\tz1\n\
    \sets-choose-singleton\t(= (set.choose (set.singleton x1)) x1)\tx1\n\
    \sets-minus-self\t(= (set.minus x1 x1) (as set.empty (Set @T0)))\tx1\
    \\t(Set @T0)\n\
    \sets-is-empty-elim\t(= (set.is_empty x1) (= x1 (as set.empty (Set @T0))))\
    \\tx1\t(Set @T0)\n\
    \sets-is-singleton-elim\t(= (set.is_singleton x1) (= x1 (set.singleton \
    \(set.choose x1))))\tx1\n\
    \str-eq-ctn-false\t(= (= (seq.++ x1 x2 x3) y1) false)\t:x1\tx2\t:x3\ty1\n\
    \str-eq-ctn-full-false1\t(= (= x1 y1) false)\tx1\ty1\n\
    \str-eq-ctn-full-false2\t(= (= x1 y1) false)\tx1\ty1\n\
    \str-eq-len-false\t(= (= x1 y1) false)\tx1\ty1\n\
    \str-substr-empty-str\t(= (seq.extract x1 n1 m1) x1)\tx1\tn1\tm1\n\
    \str-substr-empty-range\t(= (seq.extract x1 n1 m1) ($seq_empty (Seq @T0)))\
    \\tx1\tn1\tm1\t(Seq @T0)\n\
    \str-substr-empty-start\t(= (seq.extract x1 n1 m1) ($seq_empty (Seq @T0)))\
    \\tx1\tn1\tm1\t(Seq @T0)\n\
    \str-substr-empty-start-neg\t(= (seq.extract x1 n1 m1) ($seq_empty (Seq \
    \@T0)))\tx1\tn1\tm1\t(Seq @T0)\n\
    \str-substr-substr-start-geq-len\t(= (seq.extract (seq.extract x1 n1 m1) \
    \n2 m2) ($seq_empty (Seq @T0)))\tx1\tn1\tm1\tn2\tm2\t(Seq @T0)\n\
    \str-substr-eq-empty\t(= (= (seq.extract s1 n1 m1) r1) (= s1 r1))\ts1\tr1\
    \\tn1\tm1\n\
    \str-substr-z-eq-empty-leq\t(= (= (seq.extract s1 0 m1) r1) (<= m1 0))\ts1\
    \\tr1\tm1\n\
    \str-substr-eq-empty-leq-len\t(= (= (seq.extract s1 n1 m1) emp1) (<= \
    \(seq.len s1) n1))\ts1\temp1\tn1\tm1\n\
    \str-len-replace-inv\t(= (seq.len (seq.replace t1 s1 r1)) (seq.len t1))\
    \\tt1\ts1\tr1\n\
    \str-len-replace-all-inv\t(= (seq.len (seq.replace_all t1 s1 r1)) \
    \(seq.len t1))\tt1\ts1\tr1\n\
    \str-len-update-inv\t(= (seq.len (seq.update t1 n1 r1)) (seq.len t1))\tt1\
    \\tn1\tr1\n\
    \str-update-in-first-concat\t(= (seq.update (seq.++ t1 ts1) n1 s1) \
    \(seq.++ tpre1 s1 tpost1 ts1))\tt1\t:ts1\ts1\tn1\ttpre1\ttpost1\n\
    \str-len-substr-in-range\t(= (seq.len (seq.extract s1 n1 m1)) m1)\ts1\tn1\
    \\tm1\n\
    \str-concat-clash\t(= (= (seq.++ s1 s2) (seq.++ t1 t2)) false)\ts1\t:s2\
    \\tt1\t:t2\n\
    \str-concat-clash-rev\t(= (= (seq.++ s2 s1) (seq.++ t2 t1)) false)\ts1\
    \\t:s2\tt1\t:t2\n\
    \str-concat-clash2\t(= (= s1 (seq.++ t1 t2)) false)\ts1\tt1\t:t2\n\
    \str-concat-clash2-rev\t(= (= s1 (seq.++ t2 t1)) false)\ts1\tt1\t:t2\n\
    \str-concat-unify\t(= (= (seq.++ s1 s2 s3) (seq.++ s1 t1 t2)) (= \
    \(eo::list_singleton_elim str.++ (seq.++ s2 s3)) (eo::list_singleton_elim \
    \str.++ (seq.++ t1 t2))))\ts1\ts2\t:s3\tt1\t:t2\n\
    \str-concat-unify-rev\t(= (= (seq.++ s2 s3 s1) (seq.++ t1 t2 s1)) (= \
    \(eo::list_singleton_elim str.++ (seq.++ s2 s3)) (eo::list_singleton_elim \
    \str.++ (seq.++ t1 t2))))\ts1\ts2\t:s3\tt1\t:t2\n\
    \str-concat-unify-base\t(= (= s1 (seq.++ s1 t1 t2)) (= ($seq_empty (Seq \
    \@T0)) (eo::list_singleton_elim str.++ (seq.++ t1 t2))))\ts1\tt1\t:t2\
    \\t(Seq @T0)\n\
    \str-concat-unify-base-rev\t(= (= s1 (seq.++ t1 t2 s1)) (= ($seq_empty \
    \(Seq @T0)) (eo::list_singleton_elim str.++ (seq.++ t1 t2))))\ts1\tt1\t:t2\
    \\t(Seq @T0)\n\
    \str-prefixof-elim\t(= (seq.prefixof s1 t1) (= s1 (seq.extract t1 0 \
    \(seq.len s1))))\ts1\tt1\n\
    \str-suffixof-elim\t(= (seq.suffixof s1 t1) (eo::define ((_let_1 (seq.len \
    \s1))) (= s1 (seq.extract t1 (- (seq.len t1) _let_1) _let_1))))\ts1\tt1\n\
    \str-prefixof-eq\t(= (seq.prefixof s1 t1) (= s1 t1))\ts1\tt1\n\
    \str-suffixof-eq\t(= (seq.suffixof s1 t1) (= s1 t1))\ts1\tt1\n\
    \str-prefixof-one\t(= (seq.prefixof s1 t1) (seq.contains t1 s1))\ts1\tt1\n\
    \str-suffixof-one\t(= (seq.suffixof s1 t1) (seq.contains t1 s1))\ts1\tt1\n\
    \str-substr-combine1\t(= (seq.extract (seq.extract s1 n1 m1) n2 m2) \
    \(seq.extract s1 (+ n1 n2) (- m1 n2)))\ts1\tn1\tm1\tn2\tm2\n\
    \str-substr-combine2\t(= (seq.extract (seq.extract s1 n1 m1) n2 m2) \
    \(seq.extract s1 (+ n1 n2) m2))\ts1\tn1\tm1\tn2\tm2\n\
    \str-substr-combine3\t(= (seq.extract (seq.extract s1 n1 m1) n2 m2) \
    \(seq.extract s1 (+ n1 n2) m2))\ts1\tn1\tm1\tn2\tm2\n\
    \str-substr-combine4\t(= (seq.extract (seq.extract s1 n1 m1) n2 m2) \
    \(seq.extract s1 (+ n1 n2) (- m1 n2)))\ts1\tn1\tm1\tn2\tm2\n\
    \str-substr-concat1\t(= (seq.extract (seq.++ s1 s2) n1 m1) (seq.extract \
    \s1 n1 m1))\ts1\t:s2\tn1\tm1\n\
    \str-substr-concat2\t(= (seq.extract (seq.++ s1 s2 s3) n1 m1) \
    \(seq.extract (eo::list_singleton_elim str.++ (seq.++ s2 s3)) (- n1 \
    \(seq.len s1)) m1))\ts1\ts2\t:s3\tn1\tm1\n\
    \str-substr-replace\t(= (seq.extract (seq.replace s1 t1 r1) 0 n1) \
    \(seq.replace (seq.extract s1 0 n1) t1 r1))\ts1\tt1\tr1\tn1\n\
    \str-substr-full\t(= (seq.extract s1 0 n1) s1)\ts1\tn1\n\
    \str-substr-full-eq\t(= (seq.extract s1 0 n1) s1)\ts1\tn1\n\
    \str-contains-refl\t(= (seq.contains x1 x1) true)\tx1\n\
    \str-contains-concat-find\t(= (seq.contains (seq.++ xs1 z1 zs1) y1) true)\
    \\t:xs1\tz1\ty1\t:zs1\n\
    \str-contains-concat-find-contra\t(= (seq.contains y1 (seq.++ xs1 z1 \
    \zs1)) false)\t:xs1\tz1\ty1\t:zs1\n\
    \str-contains-split-char\t(= (seq.contains (seq.++ x1 y1 z1) w1) (or \
    \(seq.contains x1 w1) (seq.contains (eo::list_singleton_elim str.++ \
    \(seq.++ y1 z1)) w1)))\tx1\ty1\t:z1\tw1\n\
    \str-contains-leq-len-eq\t(= (seq.contains x1 y1) (= x1 y1))\tx1\ty1\n\
    \str-contains-emp\t(= (seq.contains x1 y1) true)\tx1\ty1\n\
    \str-contains-char\t(= (seq.contains x1 y1) (or (= ($seq_empty (Seq @T0)) \
    \y1) (= x1 y1)))\tx1\ty1\t(Seq @T0)\n\
    \str-at-elim\t(= (seq.at x1 n1) (seq.extract x1 n1 1))\tx1\tn1\n\
    \str-replace-self\t(= (seq.replace t1 t1 s1) s1)\tt1\ts1\n\
    \str-replace-id\t(= (seq.replace t1 s1 s1) t1)\tt1\ts1\n\
    \str-replace-prefix\t(= (seq.replace (seq.++ t1 t2 r1) t1 s1) (seq.++ s1 \
    \t2 r1))\tt1\tt2\t:r1\ts1\n\
    \str-replace-no-contains\t(= (seq.replace t1 s1 r1) t1)\tt1\ts1\tr1\n\
    \str-replace-find-base\t(= (seq.replace t1 s1 r1) (seq.++ tpre1 r1 \
    \tpost1))\tt1\ts1\tr1\ttpre1\ttpost1\n\
    \str-replace-find-first-concat\t(= (seq.replace (seq.++ t1 ts1) s1 r1) \
    \(seq.++ tpre1 r1 tpost1 ts1))\tt1\t:ts1\ts1\tr1\ttpre1\ttpost1\n\
    \str-replace-empty\t(= (seq.replace t1 r1 s1) (seq.++ s1 t1))\tt1\ts1\
    \\tr1\n\
    \str-replace-one-pre\t(= (seq.replace (seq.++ ts1 t1 ss1 t1) s1 r1) \
    \(seq.++ (seq.replace (eo::list_singleton_elim str.++ (seq.++ ts1 t1 \
    \ss1)) s1 r1) t1))\tt1\ts1\tr1\t:ts1\t:ss1\n\
    \str-replace-find-pre\t(= (seq.replace (seq.++ ts1 t1 ss1) t1 r1) \
    \(eo::list_singleton_elim str.++ (seq.++ (seq.replace \
    \(eo::list_singleton_elim str.++ (seq.++ ts1 t1)) t1 r1) ss1)))\tt1\tr1\
    \\t:ts1\t:ss1\n\
    \str-replace-all-no-contains\t(= (seq.replace_all t1 s1 r1) t1)\tt1\ts1\
    \\tr1\n\
    \str-replace-all-empty\t(= (seq.replace_all t1 s1 r1) t1)\tt1\ts1\tr1\n\
    \str-replace-all-id\t(= (seq.replace_all t1 s1 s1) t1)\tt1\ts1\n\
    \str-replace-all-self\t(= (seq.replace_all t1 t1 s1) s1)\tt1\ts1\n\
    \str-replace-re-none\t(= (str.replace_re t1 re.none r1) t1)\tt1\tr1\n\
    \str-replace-re-all-none\t(= (str.replace_re_all t1 re.none r1) t1)\tt1\
    \\tr1\n\
    \str-len-concat-rec\t(= (seq.len (seq.++ s1 s2 s3)) (+ (seq.len s1) \
    \(seq.len (eo::list_singleton_elim str.++ (seq.++ s2 s3)))))\ts1\ts2\
    \\t:s3\n\
    \str-len-eq-zero-concat-rec\t(= (= (seq.len (seq.++ s1 s2 s3)) 0) (and (= \
    \s1 ($seq_empty (Seq @T0))) (= (seq.len (eo::list_singleton_elim str.++ \
    \(seq.++ s2 s3))) 0)))\ts1\ts2\t:s3\t(Seq @T0)\n\
    \str-len-eq-zero-base\t(= (= (seq.len s1) 0) (= s1 ($seq_empty (Seq \
    \@T0))))\ts1\t(Seq @T0)\n\
    \str-indexof-self\t(= (seq.indexof t1 t1 n1) (eo::define ((_let_1 \
    \($seq_empty (Seq @T0)))) (seq.indexof _let_1 _let_1 n1)))\tt1\tn1\t(Seq \
    \@T0)\n\
    \str-indexof-no-contains\t(= (seq.indexof t1 s1 n1) -1)\tt1\ts1\tn1\n\
    \str-indexof-oob\t(= (seq.indexof t1 s1 n1) -1)\tt1\ts1\tn1\n\
    \str-indexof-oob2\t(= (seq.indexof t1 s1 n1) -1)\tt1\ts1\tn1\n\
    \str-indexof-contains-pre\t(= (seq.indexof (seq.++ t1 t2) s1 n1) \
    \(seq.indexof t1 s1 n1))\tt1\t:t2\ts1\tn1\n\
    \str-indexof-contains-concat-pre\t(= (seq.indexof (seq.++ t1 t2 s1 t3) t2 \
    \0) (seq.indexof (eo::list_singleton_elim str.++ (seq.++ t1 t2)) t2 0))\
    \\t:t1\tt2\t:t3\ts1\n\
    \str-indexof-find-emp\t(= (seq.indexof t1 emp1 n1) n1)\tt1\temp1\tn1\n\
    \str-indexof-eq-irr\t(= (= (seq.indexof t1 s1 n1) (seq.indexof r1 s1 n1)) \
    \true)\tt1\ts1\tr1\tn1\n\
    \str-indexof-re-none\t(= (str.indexof_re t1 re.none n1) -1)\tt1\tn1\n\
    \str-indexof-re-emp-re\t(= (str.indexof_re t1 r1 n1) n1)\tt1\tr1\tn1\n\
    \str-to-lower-concat\t(= (str.to_lower (str.++ s1 s2 s3)) (str.++ \
    \(str.to_lower s1) (str.to_lower (eo::list_singleton_elim str.++ (str.++ \
    \s2 s3)))))\ts1\ts2\t:s3\n\
    \str-to-upper-concat\t(= (str.to_upper (str.++ s1 s2 s3)) (str.++ \
    \(str.to_upper s1) (str.to_upper (eo::list_singleton_elim str.++ (str.++ \
    \s2 s3)))))\ts1\ts2\t:s3\n\
    \str-to-lower-upper\t(= (str.to_lower (str.to_upper s1)) (str.to_lower \
    \s1))\ts1\n\
    \str-to-upper-lower\t(= (str.to_upper (str.to_lower s1)) (str.to_upper \
    \s1))\ts1\n\
    \str-to-lower-len\t(= (str.len (str.to_lower s1)) (str.len s1))\ts1\n\
    \str-to-upper-len\t(= (str.len (str.to_upper s1)) (str.len s1))\ts1\n\
    \str-to-lower-from-int\t(= (str.to_lower (str.from_int n1)) (str.from_int \
    \n1))\tn1\n\
    \str-to-upper-from-int\t(= (str.to_upper (str.from_int n1)) (str.from_int \
    \n1))\tn1\n\
    \str-to-int-concat-neg-one\t(= (str.to_int (str.++ s1 s2 s3)) -1)\t:s1\ts2\
    \\t:s3\n\
    \str-is-digit-elim\t(= (str.is_digit s1) (eo::define ((_let_1 \
    \(str.to_code s1))) (and (<= 48 _let_1) (<= _let_1 57))))\ts1\n\
    \str-leq-empty\t(= (str.<= \"\" s1) true)\ts1\n\
    \str-leq-empty-eq\t(= (str.<= s1 \"\") (= s1 \"\"))\ts1\n\
    \str-leq-concat-false\t(= (str.<= (str.++ s1 t1 t2) (str.++ s1 s2 s3)) \
    \false)\t:s1\tt1\ts2\t:t2\t:s3\n\
    \str-leq-concat-true\t(= (str.<= (str.++ s1 t1 t2) (str.++ s1 s2 s3)) \
    \true)\t:s1\tt1\ts2\t:t2\t:s3\n\
    \str-leq-concat-base-1\t(= (str.<= (str.++ t1 t2) s1) (str.<= t1 s1))\tt1\
    \\t:t2\ts1\n\
    \str-leq-concat-base-2\t(= (str.<= t1 (str.++ s1 s2)) (str.<= t1 s1))\tt1\
    \\ts1\t:s2\n\
    \str-lt-elim\t(= (str.< s1 t1) (and (not (= s1 t1)) (str.<= s1 t1)))\ts1\
    \\tt1\n\
    \str-from-int-no-ctn-nondigit\t(= (str.contains (str.from_int n1) s1) \
    \false)\tn1\ts1\n\
    \str-substr-ctn-contra\t(= (seq.contains (seq.extract t1 n1 m1) s1) false)\
    \\tt1\ts1\tn1\tm1\n\
    \str-substr-ctn\t(= (seq.contains s1 (seq.extract s1 n1 m1)) true)\ts1\tn1\
    \\tm1\n\
    \str-replace-dual-ctn\t(= (seq.contains (seq.replace s1 t1 r1) u1) true)\
    \\ts1\tt1\tr1\tu1\n\
    \str-replace-dual-ctn-false\t(= (seq.contains s1 (seq.replace t1 r1 u1)) \
    \false)\ts1\tt1\tr1\tu1\n\
    \str-replace-self-ctn-simp\t(= (seq.contains s1 (seq.replace t1 s1 t1)) \
    \(seq.contains s1 t1))\ts1\tt1\n\
    \str-replace-emp-ctn-src\t(= (seq.contains s1 (seq.replace emp1 s1 t1)) \
    \(= emp1 (seq.replace emp1 s1 t1)))\ts1\tt1\temp1\n\
    \str-substr-char-start-eq-len\t(= (seq.extract x1 n1 n1) ($seq_empty (Seq \
    \@T0)))\tx1\tn1\t(Seq @T0)\n\
    \str-contains-repl-char\t(= (seq.contains (seq.replace x1 y1 z1) w1) (or \
    \(seq.contains x1 w1) (and (seq.contains x1 y1) (seq.contains z1 w1))))\
    \\tx1\ty1\tz1\tw1\n\
    \str-contains-repl-self-tgt-char\t(= (seq.contains (seq.replace x1 y1 x1) \
    \w1) (seq.contains x1 w1))\tx1\ty1\tw1\n\
    \str-contains-repl-self\t(= (seq.contains (seq.replace x1 y1 x1) y1) \
    \(seq.contains x1 y1))\tx1\ty1\n\
    \str-contains-repl-tgt\t(= (seq.contains (seq.replace x1 y1 z1) z1) (or \
    \(seq.contains x1 y1) (seq.contains x1 z1)))\tx1\ty1\tz1\n\
    \str-repl-repl-len-id\t(= (seq.replace x1 y1 x1) x1)\tx1\ty1\n\
    \str-repl-repl-src-tgt-no-ctn\t(= (seq.replace x1 w1 (seq.replace z1 x1 \
    \y1)) (seq.replace x1 w1 z1))\tx1\ty1\tz1\tw1\n\
    \str-repl-repl-tgt-self\t(= (seq.replace x1 y1 (seq.replace y1 x1 y1)) x1)\
    \\tx1\ty1\n\
    \str-repl-repl-tgt-no-ctn\t(= (seq.replace x1 y1 (seq.replace y1 z1 w1)) \
    \x1)\tx1\ty1\tz1\tw1\n\
    \str-repl-repl-src-self\t(= (seq.replace x1 (seq.replace y1 x1 y1) z1) \
    \(seq.replace x1 y1 z1))\tx1\ty1\tz1\n\
    \str-repl-repl-src-inv-no-ctn1\t(= (seq.replace x1 (seq.replace y1 x1 z1) \
    \y1) (seq.replace x1 y1 y1))\tx1\ty1\tz1\n\
    \str-repl-repl-src-inv-no-ctn2\t(= (seq.replace x1 (seq.replace y1 x1 z1) \
    \x1) (seq.replace x1 y1 x1))\tx1\ty1\tz1\n\
    \str-repl-repl-src-inv-no-ctn3\t(= (seq.replace x1 (seq.replace y1 z1 w1) \
    \u1) (seq.replace x1 y1 u1))\tx1\ty1\tz1\tw1\tu1\n\
    \str-repl-repl-dual-self\t(= (seq.replace x1 (seq.replace x1 y1 x1) x1) \
    \x1)\tx1\ty1\n\
    \str-repl-repl-dual-ite1\t(= (seq.replace x1 (seq.replace x1 y1 z1) w1) \
    \(ite (seq.contains x1 y1) x1 w1))\tx1\ty1\tz1\tw1\n\
    \str-repl-repl-dual-ite2\t(= (seq.replace x1 (seq.replace x1 y1 z1) w1) \
    \(ite (seq.contains x1 y1) x1 w1))\tx1\ty1\tz1\tw1\n\
    \str-repl-repl-lookahead-id-simp\t(= (seq.replace (seq.replace y1 w1 y1) \
    \y1 z1) (seq.replace (seq.replace y1 w1 z1) y1 z1))\ty1\tz1\tw1\n\
    \re-all-elim\t(= re.all (re.* re.allchar))\n\
    \re-opt-elim\t(= (re.opt x1) (re.union (str.to_re \"\") x1))\tx1\n\
    \re-diff-elim\t(= (re.diff x1 y1) (re.inter x1 (re.comp y1)))\tx1\ty1\n\
    \re-plus-elim\t(= (re.+ x1) (re.++ x1 (re.* x1)))\tx1\n\
    \re-repeat-elim\t(= (re.^ n1 x1) (re.loop n1 n1 x1))\tn1\tx1\n\
    \re-concat-star-swap\t(= (re.++ xs1 (re.* r1) r1 ys1) (re.++ xs1 r1 (re.* \
    \r1) ys1))\t:xs1\tr1\t:ys1\n\
    \re-concat-star-repeat\t(= (eo::define ((_let_1 (re.* r1))) (re.++ xs1 \
    \_let_1 _let_1 ys1)) (eo::list_singleton_elim re.++ (re.++ xs1 (re.* r1) \
    \ys1)))\t:xs1\tr1\t:ys1\n\
    \re-concat-star-subsume1\t(= (re.++ xs1 (re.* r1) (re.* re.allchar) ys1) \
    \(eo::list_singleton_elim re.++ (re.++ xs1 (re.* re.allchar) ys1)))\t:xs1\
    \\tr1\t:ys1\n\
    \re-concat-star-subsume2\t(= (re.++ xs1 (re.* re.allchar) (re.* r1) ys1) \
    \(eo::list_singleton_elim re.++ (re.++ xs1 (re.* re.allchar) ys1)))\t:xs1\
    \\tr1\t:ys1\n\
    \re-concat-merge\t(= (re.++ xs1 (str.to_re s1) (str.to_re t1) ys1) \
    \(eo::list_singleton_elim re.++ (re.++ xs1 (str.to_re (str.++ s1 t1)) \
    \ys1)))\t:xs1\ts1\tt1\t:ys1\n\
    \re-union-all\t(= (re.union xs1 (re.* re.allchar) ys1) (re.* re.allchar))\
    \\t:xs1\t:ys1\n\
    \re-union-const-elim\t(= (re.union (str.to_re s1) r1) r1)\tr1\ts1\n\
    \re-inter-all\t(= (re.inter xs1 (re.* re.allchar) ys1) \
    \(eo::list_singleton_elim re.inter (re.inter xs1 ys1)))\t:xs1\t:ys1\n\
    \re-star-none\t(= (re.* re.none) (str.to_re \"\"))\n\
    \re-star-emp\t(= (re.* (str.to_re \"\")) (str.to_re \"\"))\n\
    \re-star-star\t(= (re.* (re.* x1)) (re.* x1))\tx1\n\
    \re-range-refl\t(= (re.range s1 s1) (str.to_re s1))\ts1\n\
    \re-range-emp\t(= (re.range s1 t1) re.none)\ts1\tt1\n\
    \re-range-non-singleton-1\t(= (re.range s1 t1) re.none)\ts1\tt1\n\
    \re-range-non-singleton-2\t(= (re.range s1 t1) re.none)\ts1\tt1\n\
    \re-star-union-char\t(= (re.* (re.union x1 re.allchar y1)) (re.* \
    \re.allchar))\t:x1\t:y1\n\
    \re-star-union-drop-emp\t(= (re.* (re.union x1 (str.to_re \"\") y1)) \
    \(re.* (eo::list_singleton_elim re.union (re.union x1 y1))))\t:x1\t:y1\n\
    \re-loop-neg\t(= (re.loop n1 m1 r1) re.none)\tn1\tm1\tr1\n\
    \re-inter-cstring\t(= (re.inter (str.to_re s1) x1 ys1) (str.to_re s1))\tx1\
    \\t:ys1\ts1\n\
    \re-inter-cstring-neg\t(= (re.inter (str.to_re s1) x1 ys1) re.none)\tx1\
    \\t:ys1\ts1\n\
    \str-substr-len-include\t(= (seq.extract (seq.++ s1 s2) n1 m1) \
    \(seq.extract s1 n1 m1))\ts1\t:s2\tn1\tm1\n\
    \str-substr-len-include-pre\t(= (seq.extract (seq.++ s1 s2 s3) 0 n1) \
    \(seq.++ s1 (seq.extract (eo::list_singleton_elim str.++ (seq.++ s2 s3)) \
    \0 (- n1 (seq.len s1)))))\ts1\ts2\t:s3\tn1\n\
    \str-substr-len-norm\t(= (seq.extract s1 n1 m1) (seq.extract s1 n1 \
    \(seq.len s1)))\ts1\tn1\tm1\n\
    \seq-len-rev\t(= (seq.len (seq.rev x1)) (seq.len x1))\tx1\n\
    \seq-rev-rev\t(= (seq.rev (seq.rev x1)) x1)\tx1\n\
    \seq-rev-concat\t(= (seq.rev (seq.++ x1 y1 z1)) (seq.++ (seq.rev z1) \
    \(seq.rev (eo::list_singleton_elim str.++ (seq.++ x1 y1)))))\tx1\t:y1\
    \\tz1\n\
    \str-eq-repl-self-emp\t(= (= (seq.replace x1 y1 x1) emp1) (= x1 emp1))\tx1\
    \\ty1\temp1\n\
    \str-eq-repl-no-change\t(= (= (seq.replace x1 y1 z1) x1) (not \
    \(seq.contains x1 y1)))\tx1\ty1\tz1\n\
    \str-eq-repl-tgt-eq-len\t(= (= (seq.replace x1 y1 z1) z1) (or (= x1 y1) \
    \(= x1 z1)))\tx1\ty1\tz1\n\
    \str-eq-repl-len-one-emp-prefix\t(= (= (seq.replace x1 y1 emp1) emp1) \
    \(seq.prefixof x1 y1))\tx1\ty1\temp1\n\
    \str-eq-repl-emp-tgt-nemp\t(= (= (seq.replace x1 y1 z1) emp1) (and (= x1 \
    \emp1) (not (= y1 emp1))))\tx1\ty1\tz1\temp1\n\
    \str-eq-repl-nemp-src-emp\t(= (= (seq.replace emp1 x1 y1) z1) (and (= x1 \
    \emp1) (= y1 z1)))\tx1\ty1\tz1\temp1\n\
    \str-eq-repl-self-src\t(= (= (seq.replace x1 y1 x1) y1) (= x1 y1))\tx1\
    \\ty1\n\
    \seq-len-unit\t(= (seq.len (seq.unit x1)) 1)\tx1\n\
    \seq-nth-unit\t(= (seq.nth (seq.unit x1) 0) x1)\tx1\n\
    \seq-rev-unit\t(= (seq.rev (seq.unit x1)) (seq.unit x1))\tx1\n\
    \re-in-empty\t(= (str.in_re t1 re.none) false)\tt1\n\
    \re-in-sigma\t(= (str.in_re t1 re.allchar) (= (str.len t1) 1))\tt1\n\
    \re-in-sigma-star\t(= (str.in_re t1 (re.* re.allchar)) true)\tt1\n\
    \re-in-cstring\t(= (str.in_re t1 (str.to_re s1)) (= t1 s1))\tt1\ts1\n\
    \re-in-comp\t(= (str.in_re t1 (re.comp r1)) (not (str.in_re t1 r1)))\tt1\
    \\tr1\n\
    \str-in-re-union-elim\t(= (str.in_re s1 (re.union r1 r2 rs1)) (or \
    \(str.in_re s1 r1) (str.in_re s1 (eo::list_singleton_elim re.union \
    \(re.union r2 rs1)))))\ts1\tr1\tr2\t:rs1\n\
    \str-in-re-inter-elim\t(= (str.in_re s1 (re.inter r1 r2 rs1)) (and \
    \(str.in_re s1 r1) (str.in_re s1 (eo::list_singleton_elim re.inter \
    \(re.inter r2 rs1)))))\ts1\tr1\tr2\t:rs1\n\
    \str-in-re-range-elim\t(= (str.in_re s1 (re.range c1 c2)) (eo::define \
    \((_let_1 (str.to_code s1))) (and (<= (str.to_code c1) _let_1) (<= _let_1 \
    \(str.to_code c2)))))\ts1\tc1\tc2\n\
    \str-in-re-contains\t(= (eo::define ((_let_1 (re.* re.allchar))) \
    \(str.in_re t1 (re.++ _let_1 (str.to_re s1) _let_1))) (str.contains t1 \
    \s1))\tt1\ts1\n\
    \str-in-re-from-int-nemp-dig-range\t(= (eo::define ((_let_1 (re.range \
    \\"0\" \"9\"))) (str.in_re (str.from_int n1) (re.++ _let_1 (re.* \
    \_let_1)))) true)\tn1\n\
    \str-in-re-from-int-dig-range\t(= (str.in_re (str.from_int n1) (re.* \
    \(re.range \"0\" \"9\"))) true)\tn1\n\
    \eq-refl\t(= (= t1 t1) true)\tt1\n\
    \eq-symm\t(= (= t1 s1) (= s1 t1))\tt1\ts1\n\
    \eq-cond-deq\t(= (= (= t1 s1) (= t1 r1)) (and (not (= t1 s1)) (not (= t1 \
    \r1))))\tt1\ts1\tr1\n\
    \eq-ite-lift\t(= (= (ite C1 t1 s1) r1) (ite C1 (= t1 r1) (= s1 r1)))\tC1\
    \\tt1\ts1\tr1\n\
    \distinct-binary-elim\t(= (distinct t1 s1) (not (= t1 s1)))\tt1\ts1\n\
    \uf-bv2nat-int2bv\t(= (int_to_bv w1 (ubv_to_int t1)) t1)\tw1\tt1\n\
    \uf-bv2nat-int2bv-extend\t(= (int_to_bv w1 (ubv_to_int t1)) (concat (@bv \
    \0 n1) t1))\tw1\tt1\tn1\n\
    \uf-bv2nat-int2bv-extract\t(= (int_to_bv w1 (ubv_to_int t1)) (extract wm1 \
    \0 t1))\tw1\tt1\twm1\n\
    \uf-int2bv-bv2nat\t(= (ubv_to_int (int_to_bv w1 t1)) (mod_total t1 \
    \(int.pow2 w1)))\tw1\tt1\n\
    \uf-bv2nat-geq-elim\t(= (>= (ubv_to_int x1) n1) (ite (>= n1 (int.pow2 \
    \w1)) false (ite (< n1 0) true (bvuge x1 (int_to_bv w1 n1)))))\tx1\tn1\
    \\tw1\n\
    \uf-int2bv-bvult-equiv\t(= (bvult t1 s1) (< (ubv_to_int t1) (ubv_to_int \
    \s1)))\tt1\ts1\n\
    \uf-int2bv-bvule-equiv\t(= (bvule t1 s1) (<= (ubv_to_int t1) (ubv_to_int \
    \s1)))\tt1\ts1\n\
    \uf-sbv-to-int-elim\t(= (sbv_to_int t1) (eo::define ((_let_1 (ubv_to_int \
    \t1))) (ite (= (extract wm1 wm1 t1) (@bv 0 1)) _let_1 (- _let_1 n1))))\tt1\
    \\twm1\tn1\n\
    \"

    fun split c = String.tokens (fn d => d = c)

    fun arg pattern =
      if String.isPrefix ":" pattern then
        (String.extract (pattern, 1, NONE), true)
      else (pattern, false)

    fun rule fields : rule =
      {name = hd fields, conclusion = hd (tl fields),
       args = map arg (tl (tl fields))}
  in
    fun rules () = map (rule o split #"\t") (split #"\n" table)
  end

end
