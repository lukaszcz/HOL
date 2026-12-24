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
    (* A line per rule: name, args and conclusion separated by tabs; args
       are separated by ";", and ":" marks a :list one.  It is one string
       because loading a list of 426 records takes several times as long. *)
    val table = "\
    \arith-div-total-zero-real\tt1\t(= (/_total t1 0/1) 0/1)\n\
    \arith-div-total-zero-int\tt1\t(= (/_total t1 0) 0/1)\n\
    \arith-int-div-total\tt1;s1\t(= (div t1 s1) (div_total t1 s1))\n\
    \arith-int-div-total-one\tt1\t(= (div_total t1 1) t1)\n\
    \arith-int-div-total-zero\tt1\t(= (div_total t1 0) 0)\n\
    \arith-int-div-total-neg\tt1;s1\t(= (div_total t1 s1) (- (div_total t1 (- \
    \s1))))\n\
    \arith-int-mod-total\tt1;s1\t(= (mod t1 s1) (mod_total t1 s1))\n\
    \arith-int-mod-total-one\tt1\t(= (mod_total t1 1) 0)\n\
    \arith-int-mod-total-zero\tt1\t(= (mod_total t1 0) t1)\n\
    \arith-int-mod-total-neg\tt1;s1\t(= (mod_total t1 s1) (mod_total t1 (- \
    \s1)))\n\
    \arith-elim-gt\tt1;s1\t(= (> t1 s1) (not (>= s1 t1)))\n\
    \arith-elim-lt\tt1;s1\t(= (< t1 s1) (not (>= t1 s1)))\n\
    \arith-elim-int-gt\tt1;s1\t(= (> t1 s1) (>= t1 (+ s1 1)))\n\
    \arith-elim-int-lt\tt1;s1\t(= (< t1 s1) (>= s1 (+ t1 1)))\n\
    \arith-elim-leq\tt1;s1\t(= (<= t1 s1) (>= s1 t1))\n\
    \arith-leq-norm\tt1;s1\t(= (<= t1 s1) (not (>= t1 (+ s1 1))))\n\
    \arith-geq-tighten\tt1;s1\t(= (not (>= t1 s1)) (>= s1 (+ t1 1)))\n\
    \arith-geq-norm1-int\tt1;s1\t(= (>= t1 s1) (>= (- t1 s1) 0))\n\
    \arith-geq-norm1-real\tt1;s1\t(= (>= t1 s1) (>= (- t1 s1) 0/1))\n\
    \arith-eq-elim-real\tt1;s1\t(= (= t1 s1) (and (>= t1 s1) (<= t1 s1)))\n\
    \arith-eq-elim-int\tt1;s1\t(= (= t1 s1) (and (>= t1 s1) (<= t1 s1)))\n\
    \arith-to-int-elim-to-real\tx1\t(= (to_int (to_real x1)) x1)\n\
    \arith-mod-over-mod-1\tc1;r1\t(= (mod_total (mod_total r1 c1) c1) \
    \(mod_total r1 c1))\n\
    \arith-mod-over-mod\tc1;:ts1;r1;:ss1\t(= (mod_total (+ ts1 (mod_total r1 \
    \c1) ss1) c1) (mod_total (eo::list_singleton_elim + (+ ts1 r1 ss1)) c1))\n\
    \arith-mod-over-mod-mult\tc1;:ts1;r1;:ss1\t(= (mod_total (* ts1 \
    \(mod_total r1 c1) ss1) c1) (mod_total (eo::list_singleton_elim * (* ts1 \
    \r1 ss1)) c1))\n\
    \arith-int-eq-conflict\tt1;c1\t(= (= (to_real t1) c1) false)\n\
    \arith-int-geq-tighten\tt1;c1;cc1\t(= (>= (to_real t1) c1) (>= t1 cc1))\n\
    \arith-divisible-elim\tn1;t1\t(= (divisible n1 t1) (= (mod_total t1 n1) \
    \0))\n\
    \arith-abs-eq\tx1;y1\t(= (= (abs x1) (abs y1)) (or (= x1 y1) (= x1 (- \
    \y1))))\n\
    \arith-abs-int-gt\tx1;y1\t(= (> (abs x1) (abs y1)) (eo::define ((_let_1 \
    \(- y1))) (eo::define ((_let_2 (- x1))) (eo::define ((_let_3 (>= y1 0))) \
    \(ite (>= x1 0) (ite _let_3 (> x1 y1) (> x1 _let_1)) (ite _let_3 (> \
    \_let_2 y1) (> _let_2 _let_1)))))))\n\
    \arith-abs-real-gt\tx1;y1\t(= (> (abs x1) (abs y1)) (eo::define ((_let_1 \
    \(- y1))) (eo::define ((_let_2 (- x1))) (eo::define ((_let_3 (>= y1 \
    \0/1))) (ite (>= x1 0/1) (ite _let_3 (> x1 y1) (> x1 _let_1)) (ite _let_3 \
    \(> _let_2 y1) (> _let_2 _let_1)))))))\n\
    \arith-geq-ite-lift\tC1;t1;s1;r1\t(= (>= (ite C1 t1 s1) r1) (ite C1 (>= \
    \t1 r1) (>= s1 r1)))\n\
    \arith-leq-ite-lift\tC1;t1;s1;r1\t(= (<= (ite C1 t1 s1) r1) (ite C1 (<= \
    \t1 r1) (<= s1 r1)))\n\
    \arith-min-lt1\tt1;s1\t(= (<= (ite (< t1 s1) t1 s1) t1) true)\n\
    \arith-min-lt2\tt1;s1\t(= (<= (ite (< t1 s1) t1 s1) s1) true)\n\
    \arith-max-geq1\tt1;s1\t(= (>= (ite (>= t1 s1) t1 s1) t1) true)\n\
    \arith-max-geq2\tt1;s1\t(= (>= (ite (>= t1 s1) t1 s1) s1) true)\n\
    \array-read-over-write\tt1;i1;e1\t(= (select (store t1 i1 e1) i1) e1)\n\
    \array-read-over-write2\tt1;i1;j1;e1\t(= (select (store t1 i1 e1) j1) \
    \(select t1 j1))\n\
    \array-store-overwrite\tt1;i1;e1;f1\t(= (store (store t1 i1 e1) i1 f1) \
    \(store t1 i1 f1))\n\
    \array-store-self\tt1;i1\t(= (store t1 i1 (select t1 i1)) t1)\n\
    \array-read-over-write-split\tt1;i1;e1;j1\t(= (select (store t1 j1 e1) \
    \i1) (ite (= i1 j1) e1 (select t1 i1)))\n\
    \array-store-swap\tt1;i1;j1;e1;f1\t(= (store (store t1 i1 e1) j1 f1) \
    \(store (store t1 j1 f1) i1 e1))\n\
    \bool-double-not-elim\tt1\t(= (not (not t1)) t1)\n\
    \bool-not-true\tt1\t(= (not t1) true)\n\
    \bool-not-false\tt1\t(= (not t1) false)\n\
    \bool-eq-true\tt1\t(= (= t1 true) t1)\n\
    \bool-eq-false\tt1\t(= (= t1 false) (not t1))\n\
    \bool-eq-nrefl\tx1\t(= (= x1 (not x1)) false)\n\
    \bool-impl-false1\tt1\t(= (=> t1 false) (not t1))\n\
    \bool-impl-false2\tt1\t(= (=> false t1) true)\n\
    \bool-impl-true1\tt1\t(= (=> t1 true) true)\n\
    \bool-impl-true2\tt1\t(= (=> true t1) t1)\n\
    \bool-impl-elim\tt1;s1\t(= (=> t1 s1) (or (not t1) s1))\n\
    \bool-dual-impl-eq\tt1;s1\t(= (and (=> t1 s1) (=> s1 t1)) (= t1 s1))\n\
    \bool-and-conf\t:xs1;w1;:ys1;:zs1\t(= (and xs1 w1 ys1 (not w1) zs1) \
    \false)\n\
    \bool-and-conf2\t:xs1;w1;:ys1;:zs1\t(= (and xs1 (not w1) ys1 w1 zs1) \
    \false)\n\
    \bool-or-taut\t:xs1;w1;:ys1;:zs1\t(= (or xs1 w1 ys1 (not w1) zs1) true)\n\
    \bool-or-taut2\t:xs1;w1;:ys1;:zs1\t(= (or xs1 (not w1) ys1 w1 zs1) true)\n\
    \bool-or-de-morgan\tx1;y1;:zs1\t(= (not (or x1 y1 zs1)) (and (not x1) \
    \(not (eo::list_singleton_elim or (or y1 zs1)))))\n\
    \bool-implies-de-morgan\tx1;y1\t(= (not (=> x1 y1)) (and x1 (not y1)))\n\
    \bool-and-de-morgan\tx1;y1;:zs1\t(= (not (and x1 y1 zs1)) (or (not x1) \
    \(not (eo::list_singleton_elim and (and y1 zs1)))))\n\
    \bool-or-and-distrib\ty1;y2;:ys1;z1;:zs1\t(= (or (and y1 y2 ys1) z1 zs1) \
    \(and (or y1 z1 zs1) (or (eo::list_singleton_elim and (and y2 ys1)) z1 \
    \zs1)))\n\
    \bool-implies-or-distrib\ty1;y2;:ys1;z1\t(= (=> (or y1 y2 ys1) z1) (and \
    \(=> y1 z1) (=> (eo::list_singleton_elim or (or y2 ys1)) z1)))\n\
    \bool-xor-refl\tx1\t(= (xor x1 x1) false)\n\
    \bool-xor-nrefl\tx1\t(= (xor x1 (not x1)) true)\n\
    \bool-xor-false\tx1\t(= (xor x1 false) x1)\n\
    \bool-xor-true\tx1\t(= (xor x1 true) (not x1))\n\
    \bool-xor-comm\tx1;y1\t(= (xor x1 y1) (xor y1 x1))\n\
    \bool-xor-elim\tx1;y1\t(= (xor x1 y1) (= (not x1) y1))\n\
    \bool-not-xor-elim\tx1;y1\t(= (not (xor x1 y1)) (= x1 y1))\n\
    \bool-not-eq-elim1\tx1;y1\t(= (not (= x1 y1)) (= (not x1) y1))\n\
    \bool-not-eq-elim2\tx1;y1\t(= (not (= x1 y1)) (= x1 (not y1)))\n\
    \ite-neg-branch\tc1;x1;y1\t(= (ite c1 x1 y1) (= c1 x1))\n\
    \ite-then-true\tc1;x1\t(= (ite c1 true x1) (or c1 x1))\n\
    \ite-else-false\tc1;x1\t(= (ite c1 x1 false) (and c1 x1))\n\
    \ite-then-false\tc1;x1\t(= (ite c1 false x1) (and (not c1) x1))\n\
    \ite-else-true\tc1;x1\t(= (ite c1 x1 true) (or (not c1) x1))\n\
    \ite-then-lookahead-self\tc1;x1\t(= (ite c1 c1 x1) (ite c1 true x1))\n\
    \ite-else-lookahead-self\tc1;x1\t(= (ite c1 x1 c1) (ite c1 x1 false))\n\
    \ite-then-lookahead-not-self\tc1;x1\t(= (ite c1 (not c1) x1) (ite c1 \
    \false x1))\n\
    \ite-else-lookahead-not-self\tc1;x1\t(= (ite c1 x1 (not c1)) (ite c1 x1 \
    \true))\n\
    \ite-expand\tc1;x1;y1\t(= (ite c1 x1 y1) (and (or (not c1) x1) (or c1 \
    \y1)))\n\
    \bool-not-ite-elim\tc1;x1;y1\t(= (not (ite c1 x1 y1)) (ite c1 (not x1) \
    \(not y1)))\n\
    \ite-true-cond\tx1;y1\t(= (ite true x1 y1) x1)\n\
    \ite-false-cond\tx1;y1\t(= (ite false x1 y1) y1)\n\
    \ite-not-cond\tc1;x1;y1\t(= (ite (not c1) x1 y1) (ite c1 y1 x1))\n\
    \ite-eq-branch\tc1;x1\t(= (ite c1 x1 x1) x1)\n\
    \ite-then-lookahead\tc1;x1;y1;z1\t(= (ite c1 (ite c1 x1 y1) z1) (ite c1 \
    \x1 z1))\n\
    \ite-else-lookahead\tc1;x1;y1;z1\t(= (ite c1 x1 (ite c1 y1 z1)) (ite c1 \
    \x1 z1))\n\
    \ite-then-neg-lookahead\tc1;x1;y1;z1\t(= (ite c1 (ite (not c1) x1 y1) z1) \
    \(ite c1 y1 z1))\n\
    \ite-else-neg-lookahead\tc1;x1;y1;z1\t(= (ite c1 x1 (ite (not c1) y1 z1)) \
    \(ite c1 x1 y1))\n\
    \bv-concat-extract-merge\t:xs1;s1;:ys1;i1;j1;j2;k1\t(= (concat xs1 \
    \(extract k1 j2 s1) (extract j1 i1 s1) ys1) (eo::list_singleton_elim \
    \concat (concat xs1 (extract k1 i1 s1) ys1)))\n\
    \bv-extract-extract\tx1;i1;j1;k1;l1;ll1;kk1\t(= (extract l1 k1 (extract \
    \j1 i1 x1)) (extract ll1 kk1 x1))\n\
    \bv-extract-whole\tx1;n1\t(= (extract n1 0 x1) x1)\n\
    \bv-extract-concat-1\tx1;:xs1;y1;i1;j1\t(= (extract j1 i1 (concat xs1 y1 \
    \x1)) (extract j1 i1 x1))\n\
    \bv-extract-concat-2\tx1;:xs1;y1;i1;j1;u1;u2\t(= (extract j1 i1 (concat \
    \xs1 y1 x1)) (concat (extract u1 0 (eo::list_singleton_elim concat \
    \(concat xs1 y1))) (extract u2 i1 x1)))\n\
    \bv-extract-concat-3\tx1;y1;:xs1;i1;j1;u1;l1\t(= (extract j1 i1 (concat \
    \xs1 y1 x1)) (extract u1 l1 (eo::list_singleton_elim concat (concat xs1 \
    \y1))))\n\
    \bv-extract-concat-4\tx1;y1;:xs1;i1;j1\t(= (extract j1 i1 (concat x1 xs1 \
    \y1)) (extract j1 i1 (eo::list_singleton_elim concat (concat xs1 y1))))\n\
    \bv-eq-extract-elim1\tx1;y1;i1;j1;wm1;jp1;im1\t(= (= (extract j1 i1 x1) \
    \y1) (= x1 (concat (extract wm1 jp1 x1) y1 (extract im1 0 x1))))\n\
    \bv-eq-extract-elim2\tx1;y1;j1;wm1;jp1\t(= (= (extract j1 0 x1) y1) (= x1 \
    \(concat (extract wm1 jp1 x1) y1)))\n\
    \bv-eq-extract-elim3\tx1;y1;i1;j1;im1\t(= (= (extract j1 i1 x1) y1) (= x1 \
    \(concat y1 (extract im1 0 x1))))\n\
    \bv-extract-not\tx1;i1;j1\t(= (extract j1 i1 (bvnot x1)) (bvnot (extract \
    \j1 i1 x1)))\n\
    \bv-extract-sign-extend-1\tx1;low1;high1;k1\t(= (extract high1 low1 \
    \(sign_extend k1 x1)) (extract high1 low1 x1))\n\
    \bv-extract-sign-extend-2\tx1;low1;high1;k1;nm1;sn1\t(= (extract high1 \
    \low1 (sign_extend k1 x1)) (sign_extend sn1 (extract nm1 low1 x1)))\n\
    \bv-extract-sign-extend-3\tx1;low1;high1;k1;rn1;nm1\t(= (extract high1 \
    \low1 (sign_extend k1 x1)) (repeat rn1 (extract nm1 nm1 x1)))\n\
    \bv-not-xor\tx1;x2;:xs1\t(= (bvnot (bvxor x1 x2 xs1)) (bvxor (bvnot x1) \
    \x2 xs1))\n\
    \bv-and-simplify-1\t:xs1;:ys1;:zs1;x1;w1\t(= (bvand xs1 (bvnot x1) ys1 x1 \
    \zs1) (@bv 0 w1))\n\
    \bv-and-simplify-2\t:xs1;:ys1;:zs1;x1;w1\t(= (bvand xs1 x1 ys1 (bvnot x1) \
    \zs1) (@bv 0 w1))\n\
    \bv-or-simplify-1\t:xs1;:ys1;:zs1;x1;w1\t(= (bvor xs1 (bvnot x1) ys1 x1 \
    \zs1) (bvnot (@bv 0 w1)))\n\
    \bv-or-simplify-2\t:xs1;:ys1;:zs1;x1;w1\t(= (bvor xs1 x1 ys1 (bvnot x1) \
    \zs1) (bvnot (@bv 0 w1)))\n\
    \bv-xor-simplify-1\t:xs1;:ys1;:zs1;x1\t(= (bvxor xs1 x1 ys1 x1 zs1) \
    \(eo::list_singleton_elim bvxor (bvxor xs1 ys1 zs1)))\n\
    \bv-xor-simplify-2\t:xs1;:ys1;:zs1;x1\t(= (bvxor xs1 x1 ys1 (bvnot x1) \
    \zs1) (bvnot (eo::list_singleton_elim bvxor (bvxor xs1 ys1 zs1))))\n\
    \bv-xor-simplify-3\t:xs1;:ys1;:zs1;x1\t(= (bvxor xs1 (bvnot x1) ys1 x1 \
    \zs1) (bvnot (eo::list_singleton_elim bvxor (bvxor xs1 ys1 zs1))))\n\
    \bv-ult-add-one\tx1;:ys1;:zs1;c1;w1\t(= (bvult x1 (bvadd ys1 c1 zs1)) \
    \(eo::define ((_let_1 (eo::list_singleton_elim bvadd (bvadd ys1 zs1)))) \
    \(and (not (= _let_1 (bvnot (@bv 0 w1)))) (not (bvult _let_1 x1)))))\n\
    \bv-mult-slt-mult-1\tx1;y1;a1;n1;m1;tn1;an1\t(= (eo::define ((_let_1 \
    \(sign_extend m1 a1))) (bvslt (bvmul (sign_extend n1 y1) _let_1) (bvmul \
    \(sign_extend n1 x1) _let_1))) (eo::define ((_let_1 (@bv 0 an1))) (and \
    \(not (= (bvsub y1 x1) (@bv 0 tn1))) (not (= a1 _let_1)) (= (bvslt y1 x1) \
    \(bvsgt a1 _let_1)))))\n\
    \bv-mult-slt-mult-2\tx1;y1;a1;n1;m1;tn1;an1\t(= (eo::define ((_let_1 \
    \(sign_extend m1 a1))) (bvslt (bvmul (zero_extend n1 y1) _let_1) (bvmul \
    \(zero_extend n1 x1) _let_1))) (eo::define ((_let_1 (@bv 0 an1))) (and \
    \(not (= (bvsub y1 x1) (@bv 0 tn1))) (not (= a1 _let_1)) (= (bvult y1 x1) \
    \(bvsgt a1 _let_1)))))\n\
    \bv-commutative-xor\tx1;y1\t(= (bvxor x1 y1) (bvxor y1 x1))\n\
    \bv-commutative-comp\tx1;y1\t(= (bvcomp x1 y1) (bvcomp y1 x1))\n\
    \bv-zero-extend-eliminate-0\tx1\t(= (zero_extend 0 x1) x1)\n\
    \bv-sign-extend-eliminate-0\tx1\t(= (sign_extend 0 x1) x1)\n\
    \bv-not-neq\tx1\t(= (= x1 (bvnot x1)) false)\n\
    \bv-ult-ones\tx1;n1;w1\t(= (bvult x1 (@bv n1 w1)) (distinct x1 (@bv n1 \
    \w1)))\n\
    \bv-concat-merge-const\t:xs1;n1;w1;n2;w2;ww1;:zs1\t(= (concat xs1 (@bv n1 \
    \w1) (@bv n2 w2) zs1) (eo::define ((_let_1 (int.pow2 w2))) \
    \(eo::list_singleton_elim concat (concat xs1 (@bv (+ (* n1 _let_1) (mod \
    \n2 _let_1)) ww1) zs1))))\n\
    \bv-commutative-add\tx1;y1\t(= (bvadd x1 y1) (bvadd y1 x1))\n\
    \bv-sub-eliminate\tx1;y1\t(= (bvsub x1 y1) (bvadd x1 (bvneg y1)))\n\
    \bv-ite-width-one\tx1\t(= (eo::define ((_let_1 (@bv 1 1))) (ite (= x1 \
    \_let_1) _let_1 (@bv 0 1))) x1)\n\
    \bv-ite-width-one-not\tx1\t(= (eo::define ((_let_1 (@bv 0 1))) (ite (= x1 \
    \_let_1) (@bv 1 1) _let_1)) (bvnot x1))\n\
    \bv-eq-xor-solve\tx1;y1;z1\t(= (= (= (bvxor x1 y1) z1) (= x1 (bvxor z1 \
    \y1))) true)\n\
    \bv-eq-not-solve\tx1;y1\t(= (= (= (bvnot x1) y1) (= x1 (bvnot y1))) \
    \true)\n\
    \bv-ugt-eliminate\tx1;y1\t(= (bvugt x1 y1) (bvult y1 x1))\n\
    \bv-uge-eliminate\tx1;y1\t(= (bvuge x1 y1) (bvule y1 x1))\n\
    \bv-sgt-eliminate\tx1;y1\t(= (bvsgt x1 y1) (bvslt y1 x1))\n\
    \bv-sge-eliminate\tx1;y1\t(= (bvsge x1 y1) (bvsle y1 x1))\n\
    \bv-sle-eliminate\tx1;y1\t(= (bvsle x1 y1) (not (bvslt y1 x1)))\n\
    \bv-redor-eliminate\tx1;w1\t(= (bvredor x1) (bvnot (bvcomp x1 (@bv 0 \
    \w1))))\n\
    \bv-redand-eliminate\tx1;w1\t(= (bvredand x1) (bvcomp x1 (bvnot (@bv 0 \
    \w1))))\n\
    \bv-ule-eliminate\tx1;y1\t(= (bvule x1 y1) (not (bvult y1 x1)))\n\
    \bv-comp-eliminate\tx1;y1\t(= (bvcomp x1 y1) (ite (= x1 y1) (@bv 1 1) \
    \(@bv 0 1)))\n\
    \bv-rotate-left-eliminate-1\tx1;amount1;u1;u2;l1\t(= (rotate_left amount1 \
    \x1) (concat (extract u1 0 x1) (extract u2 l1 x1)))\n\
    \bv-rotate-left-eliminate-2\tx1;amount1\t(= (rotate_left amount1 x1) x1)\n\
    \bv-rotate-right-eliminate-1\tx1;amount1;u1;u2;l1\t(= (rotate_right \
    \amount1 x1) (concat (extract u1 0 x1) (extract u2 l1 x1)))\n\
    \bv-rotate-right-eliminate-2\tx1;amount1\t(= (rotate_right amount1 x1) \
    \x1)\n\
    \bv-nand-eliminate\tx1;y1\t(= (bvnand x1 y1) (bvnot (bvand x1 y1)))\n\
    \bv-nor-eliminate\tx1;y1\t(= (bvnor x1 y1) (bvnot (bvor x1 y1)))\n\
    \bv-xnor-eliminate\tx1;y1\t(= (bvxnor x1 y1) (bvnot (bvxor x1 y1)))\n\
    \bv-sdiv-eliminate\tx1;y1;nm1\t(= (bvsdiv x1 y1) (eo::define ((_let_1 \
    \(@bv 1 1))) (eo::define ((_let_2 (= (extract nm1 nm1 y1) _let_1))) \
    \(eo::define ((_let_3 (= (extract nm1 nm1 x1) _let_1))) (eo::define \
    \((_let_4 (bvudiv (ite _let_3 (bvneg x1) x1) (ite _let_2 (bvneg y1) \
    \y1)))) (ite (xor _let_3 _let_2) (bvneg _let_4) _let_4))))))\n\
    \bv-zero-extend-eliminate\tx1;n1\t(= (zero_extend n1 x1) (concat (@bv 0 \
    \n1) x1))\n\
    \bv-uaddo-eliminate\tx1;y1;w1\t(= (bvuaddo x1 y1) (eo::define ((_let_1 \
    \(@bv 0 1))) (= (extract w1 w1 (bvadd (concat _let_1 x1) (concat _let_1 \
    \y1))) (@bv 1 1))))\n\
    \bv-saddo-eliminate\tx1;y1;wm1\t(= (bvsaddo x1 y1) (eo::define ((_let_1 \
    \(@bv 1 1))) (eo::define ((_let_2 (extract wm1 wm1 (bvadd x1 y1)))) \
    \(eo::define ((_let_3 (@bv 0 1))) (eo::define ((_let_4 (extract wm1 wm1 \
    \y1))) (eo::define ((_let_5 (extract wm1 wm1 x1))) (or (and (and (= \
    \_let_5 _let_1) (= _let_4 _let_1)) (= _let_2 _let_3)) (and (and (= _let_5 \
    \_let_3) (= _let_4 _let_3)) (= _let_2 _let_1)))))))))\n\
    \bv-sdivo-eliminate\tx1;y1;w1;wm1\t(= (bvsdivo x1 y1) (and (= x1 (concat \
    \(@bv 1 1) (@bv 0 wm1))) (= y1 (bvnot (@bv 0 w1)))))\n\
    \bv-smod-eliminate\tx1;y1;w1;wm1\t(= (bvsmod x1 y1) (eo::define ((_let_1 \
    \(@bv 0 1))) (eo::define ((_let_2 (extract wm1 wm1 y1))) (eo::define \
    \((_let_3 (= _let_2 _let_1))) (eo::define ((_let_4 (extract wm1 wm1 x1))) \
    \(eo::define ((_let_5 (= _let_4 _let_1))) (eo::define ((_let_6 (bvurem \
    \(ite _let_5 x1 (bvneg x1)) (ite _let_3 y1 (bvneg y1))))) (eo::define \
    \((_let_7 (bvneg _let_6))) (eo::define ((_let_8 (@bv 1 1))) (ite (= \
    \_let_6 (@bv 0 w1)) _let_6 (ite (and _let_5 _let_3) _let_6 (ite (and (= \
    \_let_4 _let_8) _let_3) (bvadd _let_7 y1) (ite (and _let_5 (= _let_2 \
    \_let_8)) (bvadd _let_6 y1) _let_7)))))))))))))\n\
    \bv-srem-eliminate\tx1;y1;nm1\t(= (bvsrem x1 y1) (eo::define ((_let_1 \
    \(@bv 1 1))) (eo::define ((_let_2 (= (extract nm1 nm1 x1) _let_1))) \
    \(eo::define ((_let_3 (bvurem (ite _let_2 (bvneg x1) x1) (ite (= (extract \
    \nm1 nm1 y1) _let_1) (bvneg y1) y1)))) (ite _let_2 (bvneg _let_3) \
    \_let_3)))))\n\
    \bv-usubo-eliminate\tx1;y1;n1\t(= (bvusubo x1 y1) (= (extract n1 n1 \
    \(bvsub (zero_extend 1 x1) (zero_extend 1 y1))) (@bv 1 1)))\n\
    \bv-ssubo-eliminate\tx1;y1;nm1\t(= (bvssubo x1 y1) (eo::define ((_let_1 \
    \(@bv 1 1))) (eo::define ((_let_2 (extract nm1 nm1 (bvsub x1 y1)))) \
    \(eo::define ((_let_3 (extract nm1 nm1 y1))) (eo::define ((_let_4 (@bv 0 \
    \1))) (eo::define ((_let_5 (extract nm1 nm1 x1))) (or (and (and (= _let_5 \
    \_let_1) (= _let_3 _let_4)) (= _let_2 _let_4)) (and (and (= _let_5 \
    \_let_4) (= _let_3 _let_1)) (= _let_2 _let_1)))))))))\n\
    \bv-nego-eliminate\tx1;n1\t(= (bvnego x1) (= x1 (concat (@bv 1 1) (@bv 0 \
    \n1))))\n\
    \bv-ite-equal-children\tc1;x1\t(= (bvite c1 x1 x1) x1)\n\
    \bv-ite-const-children-1\tc1\t(= (bvite c1 (@bv 0 1) (@bv 1 1)) (bvnot \
    \c1))\n\
    \bv-ite-const-children-2\tc1\t(= (bvite c1 (@bv 1 1) (@bv 0 1)) c1)\n\
    \bv-ite-equal-cond-1\tc1;t1;e1;e2\t(= (bvite c1 (bvite c1 t1 e1) e2) \
    \(bvite c1 t1 e2))\n\
    \bv-ite-equal-cond-2\tc1;t1;t2;e1\t(= (bvite c1 t1 (bvite c1 t2 e1)) \
    \(bvite c1 t1 e1))\n\
    \bv-ite-equal-cond-3\tc1;t1;e1;t2;e2\t(= (bvite c1 (bvite c1 t1 e1) \
    \(bvite c1 t2 e2)) (bvite c1 t1 e2))\n\
    \bv-ite-merge-then-if\tc1;c2;t1;e1\t(= (bvite c1 (bvite c2 t1 e1) t1) \
    \(bvite (bvand c1 (bvnot c2)) e1 t1))\n\
    \bv-ite-merge-else-if\tc1;c2;t1;e1\t(= (bvite c1 (bvite c2 t1 e1) e1) \
    \(bvite (bvand c1 c2) t1 e1))\n\
    \bv-ite-merge-then-else\tc1;c2;t1;e1\t(= (bvite c1 t1 (bvite c2 t1 e1)) \
    \(bvite (bvand (bvnot c1) (bvnot c2)) e1 t1))\n\
    \bv-ite-merge-else-else\tc1;c2;t1;t2\t(= (bvite c1 t2 (bvite c2 t1 t2)) \
    \(bvite (bvand (bvnot c1) c2) t1 t2))\n\
    \bv-shl-by-const-0\tx1;sz1\t(= (bvshl x1 (@bv 0 sz1)) x1)\n\
    \bv-shl-by-const-1\tx1;amount1;sz1;en1\t(= (bvshl x1 (@bv amount1 sz1)) \
    \(concat (extract en1 0 x1) (@bv 0 amount1)))\n\
    \bv-shl-by-const-2\tx1;amount1;sz1;w1\t(= (bvshl x1 (@bv amount1 sz1)) \
    \(@bv 0 w1))\n\
    \bv-lshr-by-const-0\tx1;sz1\t(= (bvlshr x1 (@bv 0 sz1)) x1)\n\
    \bv-lshr-by-const-1\tx1;amount1;sz1;nm1\t(= (bvlshr x1 (@bv amount1 sz1)) \
    \(concat (@bv 0 amount1) (extract nm1 amount1 x1)))\n\
    \bv-lshr-by-const-2\tx1;amount1;sz1\t(= (bvlshr x1 (@bv amount1 sz1)) \
    \(@bv 0 sz1))\n\
    \bv-ashr-by-const-0\tx1;sz1\t(= (bvashr x1 (@bv 0 sz1)) x1)\n\
    \bv-ashr-by-const-1\tx1;amount1;sz1;nm1\t(= (bvashr x1 (@bv amount1 sz1)) \
    \(concat (repeat amount1 (extract nm1 nm1 x1)) (extract nm1 amount1 \
    \x1)))\n\
    \bv-ashr-by-const-2\tx1;amount1;sz1;nm1;rn1\t(= (bvashr x1 (@bv amount1 \
    \sz1)) (repeat rn1 (extract nm1 nm1 x1)))\n\
    \bv-and-concat-pullup\t:xs1;:ws1;y1;z1;:ys1;nxm1;ny1;nym1\t(= (bvand xs1 \
    \(concat ys1 z1 y1) ws1) (eo::define ((_let_1 (eo::list_singleton_elim \
    \bvand (bvand xs1 ws1)))) (concat (bvand (extract nxm1 ny1 _let_1) \
    \(eo::list_singleton_elim concat (concat ys1 z1))) (bvand (extract nym1 0 \
    \_let_1) y1))))\n\
    \bv-or-concat-pullup\t:xs1;:ws1;y1;z1;:ys1;nxm1;ny1;nym1\t(= (bvor xs1 \
    \(concat ys1 z1 y1) ws1) (eo::define ((_let_1 (eo::list_singleton_elim \
    \bvor (bvor xs1 ws1)))) (concat (bvor (extract nxm1 ny1 _let_1) \
    \(eo::list_singleton_elim concat (concat ys1 z1))) (bvor (extract nym1 0 \
    \_let_1) y1))))\n\
    \bv-xor-concat-pullup\t:xs1;:ws1;y1;z1;:ys1;nxm1;ny1;nym1\t(= (bvxor xs1 \
    \(concat ys1 z1 y1) ws1) (eo::define ((_let_1 (eo::list_singleton_elim \
    \bvxor (bvxor xs1 ws1)))) (concat (bvxor (extract nxm1 ny1 _let_1) \
    \(eo::list_singleton_elim concat (concat ys1 z1))) (bvxor (extract nym1 0 \
    \_let_1) y1))))\n\
    \bv-and-concat-pullup2\t:xs1;:ws1;y1;z1;:ys1;nxm1;ny1;nym1\t(= (bvand xs1 \
    \(concat z1 y1 ys1) ws1) (eo::define ((_let_1 (eo::list_singleton_elim \
    \bvand (bvand xs1 ws1)))) (concat (bvand (extract nxm1 ny1 _let_1) z1) \
    \(bvand (extract nym1 0 _let_1) (eo::list_singleton_elim concat (concat \
    \y1 ys1))))))\n\
    \bv-or-concat-pullup2\t:xs1;:ws1;y1;z1;:ys1;nxm1;ny1;nym1\t(= (bvor xs1 \
    \(concat z1 y1 ys1) ws1) (eo::define ((_let_1 (eo::list_singleton_elim \
    \bvor (bvor xs1 ws1)))) (concat (bvor (extract nxm1 ny1 _let_1) z1) (bvor \
    \(extract nym1 0 _let_1) (eo::list_singleton_elim concat (concat y1 \
    \ys1))))))\n\
    \bv-xor-concat-pullup2\t:xs1;:ws1;y1;z1;:ys1;nxm1;ny1;nym1\t(= (bvxor xs1 \
    \(concat z1 y1 ys1) ws1) (eo::define ((_let_1 (eo::list_singleton_elim \
    \bvxor (bvxor xs1 ws1)))) (concat (bvxor (extract nxm1 ny1 _let_1) z1) \
    \(bvxor (extract nym1 0 _let_1) (eo::list_singleton_elim concat (concat \
    \y1 ys1))))))\n\
    \bv-and-concat-pullup3\t:xs1;:ws1;y1;z1;u1;nxm1;nyu1;nyum1;nu1;num1\t(= \
    \(bvand xs1 (concat z1 y1 u1) ws1) (eo::define ((_let_1 \
    \(eo::list_singleton_elim bvand (bvand xs1 ws1)))) (concat (bvand \
    \(extract nxm1 nyu1 _let_1) z1) (bvand (extract nyum1 nu1 _let_1) y1) \
    \(bvand (extract num1 0 _let_1) u1))))\n\
    \bv-or-concat-pullup3\t:xs1;:ws1;y1;z1;u1;nxm1;nyu1;nyum1;nu1;num1\t(= \
    \(bvor xs1 (concat z1 y1 u1) ws1) (eo::define ((_let_1 \
    \(eo::list_singleton_elim bvor (bvor xs1 ws1)))) (concat (bvor (extract \
    \nxm1 nyu1 _let_1) z1) (bvor (extract nyum1 nu1 _let_1) y1) (bvor \
    \(extract num1 0 _let_1) u1))))\n\
    \bv-xor-concat-pullup3\t:xs1;:ws1;y1;z1;u1;nxm1;nyu1;nyum1;nu1;num1\t(= \
    \(bvxor xs1 (concat z1 y1 u1) ws1) (eo::define ((_let_1 \
    \(eo::list_singleton_elim bvxor (bvxor xs1 ws1)))) (concat (bvxor \
    \(extract nxm1 nyu1 _let_1) z1) (bvxor (extract nyum1 nu1 _let_1) y1) \
    \(bvxor (extract num1 0 _let_1) u1))))\n\
    \bv-xor-duplicate\tx1;w1\t(= (bvxor x1 x1) (@bv 0 w1))\n\
    \bv-xor-ones\t:xs1;:zs1;n1;w1\t(= (bvxor xs1 (@bv n1 w1) zs1) (bvnot \
    \(eo::list_singleton_elim bvxor (bvxor xs1 zs1))))\n\
    \bv-xor-not\tx1;y1\t(= (bvxor (bvnot x1) (bvnot y1)) (bvxor x1 y1))\n\
    \bv-not-idemp\tx1\t(= (bvnot (bvnot x1)) x1)\n\
    \bv-ult-zero-1\tx1;n1\t(= (bvult (@bv 0 n1) x1) (not (= x1 (@bv 0 n1))))\n\
    \bv-ult-zero-2\tx1;n1\t(= (bvult x1 (@bv 0 n1)) false)\n\
    \bv-ult-self\tx1\t(= (bvult x1 x1) false)\n\
    \bv-lt-self\tx1\t(= (bvslt x1 x1) false)\n\
    \bv-ule-self\tx1\t(= (bvule x1 x1) true)\n\
    \bv-ule-zero\tx1;n1\t(= (bvule x1 (@bv 0 n1)) (= x1 (@bv 0 n1)))\n\
    \bv-zero-ule\tx1;n1\t(= (bvule (@bv 0 n1) x1) true)\n\
    \bv-sle-self\tx1\t(= (bvsle x1 x1) true)\n\
    \bv-ule-max\tx1;n1;w1\t(= (bvule x1 (@bv n1 w1)) true)\n\
    \bv-not-ult\tx1;y1\t(= (not (bvult x1 y1)) (bvule y1 x1))\n\
    \bv-mult-pow2-1\t:xs1;:ys1;z1;size1;n1;exponent1;u1\t(= (bvmul xs1 z1 \
    \(@bv n1 size1) ys1) (concat (extract u1 0 (eo::list_singleton_elim bvmul \
    \(bvmul xs1 z1 ys1))) (@bv 0 exponent1)))\n\
    \bv-mult-pow2-2\t:xs1;:ys1;z1;size1;n1;exponent1;u1\t(= (bvmul xs1 z1 \
    \(@bv n1 size1) ys1) (concat (extract u1 0 (bvneg \
    \(eo::list_singleton_elim bvmul (bvmul xs1 z1 ys1)))) (@bv 0 \
    \exponent1)))\n\
    \bv-mult-pow2-2b\tz1;size1;n1;exponent1;u1\t(= (bvmul z1 (@bv n1 size1)) \
    \(concat (extract u1 0 (bvneg z1)) (@bv 0 exponent1)))\n\
    \bv-extract-mult-leading-bit\thigh1;low1;x1i1;x1in1;x1;y1i1;y1in1;y1;w1\
    \\t(= (extract high1 low1 (bvmul (concat (@bv x1i1 x1in1) x1) (concat \
    \(@bv y1i1 y1in1) y1))) (@bv 0 w1))\n\
    \bv-udiv-pow2-not-one\tx1;v1;n1;power1;nm1\t(= (bvudiv x1 (@bv v1 n1)) \
    \(concat (@bv 0 power1) (extract nm1 power1 x1)))\n\
    \bv-udiv-zero\tx1;n1\t(= (bvudiv x1 (@bv 0 n1)) (bvnot (@bv 0 n1)))\n\
    \bv-udiv-one\tx1;n1\t(= (bvudiv x1 (@bv 1 n1)) x1)\n\
    \bv-urem-pow2-not-one\tx1;v1;n1;nmp1;pm1\t(= (bvurem x1 (@bv v1 n1)) \
    \(concat (@bv 0 nmp1) (extract pm1 0 x1)))\n\
    \bv-urem-one\tx1;n1\t(= (bvurem x1 (@bv 1 n1)) (@bv 0 n1))\n\
    \bv-urem-self\tx1;w1\t(= (bvurem x1 x1) (@bv 0 w1))\n\
    \bv-shl-zero\ta1;n1\t(= (bvshl (@bv 0 n1) a1) (@bv 0 n1))\n\
    \bv-lshr-zero\ta1;n1\t(= (bvlshr (@bv 0 n1) a1) (@bv 0 n1))\n\
    \bv-ashr-zero\ta1;n1\t(= (bvashr (@bv 0 n1) a1) (@bv 0 n1))\n\
    \bv-ugt-urem\ty1;x1;w1\t(= (bvugt (bvurem y1 x1) x1) (eo::define ((_let_1 \
    \(@bv 0 w1))) (and (= x1 _let_1) (bvugt y1 _let_1))))\n\
    \bv-ult-one\tx1;n1\t(= (bvult x1 (@bv 1 n1)) (= x1 (@bv 0 n1)))\n\
    \bv-merge-sign-extend-1\tx1;i1;j1;k1\t(= (sign_extend i1 (sign_extend j1 \
    \x1)) (sign_extend k1 x1))\n\
    \bv-merge-sign-extend-2\tx1;i1;j1;k1\t(= (sign_extend i1 (zero_extend j1 \
    \x1)) (zero_extend k1 x1))\n\
    \bv-sign-extend-eq-const-1\tx1;m1;c1;nm1;mp1;nm2;nmm1\t(= (= (sign_extend \
    \m1 x1) (@bv c1 nm1)) (eo::define ((_let_1 (@bv c1 nm1))) (eo::define \
    \((_let_2 (@bv 0 mp1))) (eo::define ((_let_3 (extract nmm1 nm2 _let_1))) \
    \(and (or (= _let_3 _let_2) (= _let_3 (bvnot _let_2))) (= x1 (extract nm2 \
    \0 _let_1)))))))\n\
    \bv-sign-extend-eq-const-2\tx1;m1;c1;nm1;mp1;nm2;nmm1\t(= (= (@bv c1 nm1) \
    \(sign_extend m1 x1)) (eo::define ((_let_1 (@bv c1 nm1))) (eo::define \
    \((_let_2 (@bv 0 mp1))) (eo::define ((_let_3 (extract nmm1 nm2 _let_1))) \
    \(and (or (= _let_3 _let_2) (= _let_3 (bvnot _let_2))) (= x1 (extract nm2 \
    \0 _let_1)))))))\n\
    \bv-zero-extend-eq-const-1\tx1;m1;c1;nm1;nm2;nmm1\t(= (= (zero_extend m1 \
    \x1) (@bv c1 nm1)) (eo::define ((_let_1 (@bv c1 nm1))) (and (= (extract \
    \nmm1 nm2 _let_1) (@bv 0 m1)) (= x1 (extract nm2 0 _let_1)))))\n\
    \bv-zero-extend-eq-const-2\tx1;m1;c1;nm1;nm2;nmm1\t(= (= (@bv c1 nm1) \
    \(zero_extend m1 x1)) (eo::define ((_let_1 (@bv c1 nm1))) (and (= \
    \(extract nmm1 nm2 _let_1) (@bv 0 m1)) (= x1 (extract nm2 0 _let_1)))))\n\
    \bv-zero-extend-ult-const-1\tx1;m1;c1;nm1;nm2\t(= (bvult (zero_extend m1 \
    \x1) (@bv c1 nm1)) (bvult x1 (extract nm2 0 (@bv c1 nm1))))\n\
    \bv-zero-extend-ult-const-2\tx1;m1;c1;nm1;nm2\t(= (bvult (@bv c1 nm1) \
    \(zero_extend m1 x1)) (bvult (extract nm2 0 (@bv c1 nm1)) x1))\n\
    \bv-sign-extend-ult-const-1\tx1;m1;c1;nm1;nm2\t(= (bvult (sign_extend m1 \
    \x1) (@bv c1 nm1)) (bvult x1 (extract nm2 0 (@bv c1 nm1))))\n\
    \bv-sign-extend-ult-const-2\tx1;m1;c1;nm1;nm2\t(= (bvult (sign_extend m1 \
    \x1) (@bv c1 nm1)) (= (extract nm2 nm2 x1) (@bv 0 1)))\n\
    \bv-sign-extend-ult-const-3\tx1;m1;c1;nm1;nm2\t(= (bvult (@bv c1 nm1) \
    \(sign_extend m1 x1)) (bvult (extract nm2 0 (@bv c1 nm1)) x1))\n\
    \bv-sign-extend-ult-const-4\tx1;m1;c1;nm1;nm2\t(= (bvult (@bv c1 nm1) \
    \(sign_extend m1 x1)) (= (extract nm2 nm2 x1) (@bv 1 1)))\n\
    \sets-eq-singleton-emp\tx1;y1;(Set @T0)\t(= (= x1 (set.singleton y1)) \
    \false)\n\
    \sets-member-singleton\tx1;y1\t(= (set.member x1 (set.singleton y1)) (= \
    \x1 y1))\n\
    \sets-member-emp\tx1;y1;(Set @T1)\t(= (set.member x1 y1) false)\n\
    \sets-subset-elim\tx1;y1\t(= (set.subset x1 y1) (= (set.union x1 y1) \
    \y1))\n\
    \sets-union-comm\tx1;y1\t(= (set.union x1 y1) (set.union y1 x1))\n\
    \sets-inter-comm\tx1;y1\t(= (set.inter x1 y1) (set.inter y1 x1))\n\
    \sets-inter-emp1\tx1;y1;(Set @T0)\t(= (set.inter x1 y1) x1)\n\
    \sets-inter-emp2\tx1;y1;(Set @T1)\t(= (set.inter x1 y1) y1)\n\
    \sets-minus-emp1\tx1;y1;(Set @T0)\t(= (set.minus x1 y1) x1)\n\
    \sets-minus-emp2\tx1;y1;(Set @T1)\t(= (set.minus x1 y1) x1)\n\
    \sets-union-emp1\tx1;y1;(Set @T0)\t(= (set.union x1 y1) y1)\n\
    \sets-union-emp2\tx1;y1;(Set @T1)\t(= (set.union x1 y1) x1)\n\
    \sets-inter-member\tx1;y1;z1\t(= (set.member x1 (set.inter y1 z1)) (and \
    \(set.member x1 y1) (set.member x1 z1)))\n\
    \sets-minus-member\tx1;y1;z1\t(= (set.member x1 (set.minus y1 z1)) (and \
    \(set.member x1 y1) (not (set.member x1 z1))))\n\
    \sets-union-member\tx1;y1;z1\t(= (set.member x1 (set.union y1 z1)) (or \
    \(set.member x1 y1) (set.member x1 z1)))\n\
    \sets-choose-singleton\tx1\t(= (set.choose (set.singleton x1)) x1)\n\
    \sets-minus-self\tx1;(Set @T0)\t(= (set.minus x1 x1) (as set.empty (Set \
    \@T0)))\n\
    \sets-is-empty-elim\tx1;(Set @T0)\t(= (set.is_empty x1) (= x1 (as \
    \set.empty (Set @T0))))\n\
    \sets-is-singleton-elim\tx1\t(= (set.is_singleton x1) (= x1 \
    \(set.singleton (set.choose x1))))\n\
    \str-eq-ctn-false\t:x1;x2;:x3;y1\t(= (= (seq.++ x1 x2 x3) y1) false)\n\
    \str-eq-ctn-full-false1\tx1;y1\t(= (= x1 y1) false)\n\
    \str-eq-ctn-full-false2\tx1;y1\t(= (= x1 y1) false)\n\
    \str-eq-len-false\tx1;y1\t(= (= x1 y1) false)\n\
    \str-substr-empty-str\tx1;n1;m1\t(= (seq.extract x1 n1 m1) x1)\n\
    \str-substr-empty-range\tx1;n1;m1;(Seq @T0)\t(= (seq.extract x1 n1 m1) \
    \($seq_empty (Seq @T0)))\n\
    \str-substr-empty-start\tx1;n1;m1;(Seq @T0)\t(= (seq.extract x1 n1 m1) \
    \($seq_empty (Seq @T0)))\n\
    \str-substr-empty-start-neg\tx1;n1;m1;(Seq @T0)\t(= (seq.extract x1 n1 \
    \m1) ($seq_empty (Seq @T0)))\n\
    \str-substr-substr-start-geq-len\tx1;n1;m1;n2;m2;(Seq @T0)\t(= \
    \(seq.extract (seq.extract x1 n1 m1) n2 m2) ($seq_empty (Seq @T0)))\n\
    \str-substr-eq-empty\ts1;r1;n1;m1\t(= (= (seq.extract s1 n1 m1) r1) (= s1 \
    \r1))\n\
    \str-substr-z-eq-empty-leq\ts1;r1;m1\t(= (= (seq.extract s1 0 m1) r1) (<= \
    \m1 0))\n\
    \str-substr-eq-empty-leq-len\ts1;emp1;n1;m1\t(= (= (seq.extract s1 n1 m1) \
    \emp1) (<= (seq.len s1) n1))\n\
    \str-len-replace-inv\tt1;s1;r1\t(= (seq.len (seq.replace t1 s1 r1)) \
    \(seq.len t1))\n\
    \str-len-replace-all-inv\tt1;s1;r1\t(= (seq.len (seq.replace_all t1 s1 \
    \r1)) (seq.len t1))\n\
    \str-len-update-inv\tt1;n1;r1\t(= (seq.len (seq.update t1 n1 r1)) \
    \(seq.len t1))\n\
    \str-update-in-first-concat\tt1;:ts1;s1;n1;tpre1;tpost1\t(= (seq.update \
    \(seq.++ t1 ts1) n1 s1) (seq.++ tpre1 s1 tpost1 ts1))\n\
    \str-len-substr-in-range\ts1;n1;m1\t(= (seq.len (seq.extract s1 n1 m1)) \
    \m1)\n\
    \str-concat-clash\ts1;:s2;t1;:t2\t(= (= (seq.++ s1 s2) (seq.++ t1 t2)) \
    \false)\n\
    \str-concat-clash-rev\ts1;:s2;t1;:t2\t(= (= (seq.++ s2 s1) (seq.++ t2 \
    \t1)) false)\n\
    \str-concat-clash2\ts1;t1;:t2\t(= (= s1 (seq.++ t1 t2)) false)\n\
    \str-concat-clash2-rev\ts1;t1;:t2\t(= (= s1 (seq.++ t2 t1)) false)\n\
    \str-concat-unify\ts1;s2;:s3;t1;:t2\t(= (= (seq.++ s1 s2 s3) (seq.++ s1 \
    \t1 t2)) (= (eo::list_singleton_elim str.++ (seq.++ s2 s3)) \
    \(eo::list_singleton_elim str.++ (seq.++ t1 t2))))\n\
    \str-concat-unify-rev\ts1;s2;:s3;t1;:t2\t(= (= (seq.++ s2 s3 s1) (seq.++ \
    \t1 t2 s1)) (= (eo::list_singleton_elim str.++ (seq.++ s2 s3)) \
    \(eo::list_singleton_elim str.++ (seq.++ t1 t2))))\n\
    \str-concat-unify-base\ts1;t1;:t2;(Seq @T0)\t(= (= s1 (seq.++ s1 t1 t2)) \
    \(= ($seq_empty (Seq @T0)) (eo::list_singleton_elim str.++ (seq.++ t1 \
    \t2))))\n\
    \str-concat-unify-base-rev\ts1;t1;:t2;(Seq @T0)\t(= (= s1 (seq.++ t1 t2 \
    \s1)) (= ($seq_empty (Seq @T0)) (eo::list_singleton_elim str.++ (seq.++ \
    \t1 t2))))\n\
    \str-prefixof-elim\ts1;t1\t(= (seq.prefixof s1 t1) (= s1 (seq.extract t1 \
    \0 (seq.len s1))))\n\
    \str-suffixof-elim\ts1;t1\t(= (seq.suffixof s1 t1) (eo::define ((_let_1 \
    \(seq.len s1))) (= s1 (seq.extract t1 (- (seq.len t1) _let_1) _let_1))))\n\
    \str-prefixof-eq\ts1;t1\t(= (seq.prefixof s1 t1) (= s1 t1))\n\
    \str-suffixof-eq\ts1;t1\t(= (seq.suffixof s1 t1) (= s1 t1))\n\
    \str-prefixof-one\ts1;t1\t(= (seq.prefixof s1 t1) (seq.contains t1 s1))\n\
    \str-suffixof-one\ts1;t1\t(= (seq.suffixof s1 t1) (seq.contains t1 s1))\n\
    \str-substr-combine1\ts1;n1;m1;n2;m2\t(= (seq.extract (seq.extract s1 n1 \
    \m1) n2 m2) (seq.extract s1 (+ n1 n2) (- m1 n2)))\n\
    \str-substr-combine2\ts1;n1;m1;n2;m2\t(= (seq.extract (seq.extract s1 n1 \
    \m1) n2 m2) (seq.extract s1 (+ n1 n2) m2))\n\
    \str-substr-combine3\ts1;n1;m1;n2;m2\t(= (seq.extract (seq.extract s1 n1 \
    \m1) n2 m2) (seq.extract s1 (+ n1 n2) m2))\n\
    \str-substr-combine4\ts1;n1;m1;n2;m2\t(= (seq.extract (seq.extract s1 n1 \
    \m1) n2 m2) (seq.extract s1 (+ n1 n2) (- m1 n2)))\n\
    \str-substr-concat1\ts1;:s2;n1;m1\t(= (seq.extract (seq.++ s1 s2) n1 m1) \
    \(seq.extract s1 n1 m1))\n\
    \str-substr-concat2\ts1;s2;:s3;n1;m1\t(= (seq.extract (seq.++ s1 s2 s3) \
    \n1 m1) (seq.extract (eo::list_singleton_elim str.++ (seq.++ s2 s3)) (- \
    \n1 (seq.len s1)) m1))\n\
    \str-substr-replace\ts1;t1;r1;n1\t(= (seq.extract (seq.replace s1 t1 r1) \
    \0 n1) (seq.replace (seq.extract s1 0 n1) t1 r1))\n\
    \str-substr-full\ts1;n1\t(= (seq.extract s1 0 n1) s1)\n\
    \str-substr-full-eq\ts1;n1\t(= (seq.extract s1 0 n1) s1)\n\
    \str-contains-refl\tx1\t(= (seq.contains x1 x1) true)\n\
    \str-contains-concat-find\t:xs1;z1;y1;:zs1\t(= (seq.contains (seq.++ xs1 \
    \z1 zs1) y1) true)\n\
    \str-contains-concat-find-contra\t:xs1;z1;y1;:zs1\t(= (seq.contains y1 \
    \(seq.++ xs1 z1 zs1)) false)\n\
    \str-contains-split-char\tx1;y1;:z1;w1\t(= (seq.contains (seq.++ x1 y1 \
    \z1) w1) (or (seq.contains x1 w1) (seq.contains (eo::list_singleton_elim \
    \str.++ (seq.++ y1 z1)) w1)))\n\
    \str-contains-leq-len-eq\tx1;y1\t(= (seq.contains x1 y1) (= x1 y1))\n\
    \str-contains-emp\tx1;y1\t(= (seq.contains x1 y1) true)\n\
    \str-contains-char\tx1;y1;(Seq @T0)\t(= (seq.contains x1 y1) (or (= \
    \($seq_empty (Seq @T0)) y1) (= x1 y1)))\n\
    \str-at-elim\tx1;n1\t(= (seq.at x1 n1) (seq.extract x1 n1 1))\n\
    \str-replace-self\tt1;s1\t(= (seq.replace t1 t1 s1) s1)\n\
    \str-replace-id\tt1;s1\t(= (seq.replace t1 s1 s1) t1)\n\
    \str-replace-prefix\tt1;t2;:r1;s1\t(= (seq.replace (seq.++ t1 t2 r1) t1 \
    \s1) (seq.++ s1 t2 r1))\n\
    \str-replace-no-contains\tt1;s1;r1\t(= (seq.replace t1 s1 r1) t1)\n\
    \str-replace-find-base\tt1;s1;r1;tpre1;tpost1\t(= (seq.replace t1 s1 r1) \
    \(seq.++ tpre1 r1 tpost1))\n\
    \str-replace-find-first-concat\tt1;:ts1;s1;r1;tpre1;tpost1\t(= \
    \(seq.replace (seq.++ t1 ts1) s1 r1) (seq.++ tpre1 r1 tpost1 ts1))\n\
    \str-replace-empty\tt1;s1;r1\t(= (seq.replace t1 r1 s1) (seq.++ s1 t1))\n\
    \str-replace-one-pre\tt1;s1;r1;:ts1;:ss1\t(= (seq.replace (seq.++ ts1 t1 \
    \ss1 t1) s1 r1) (seq.++ (seq.replace (eo::list_singleton_elim str.++ \
    \(seq.++ ts1 t1 ss1)) s1 r1) t1))\n\
    \str-replace-find-pre\tt1;r1;:ts1;:ss1\t(= (seq.replace (seq.++ ts1 t1 \
    \ss1) t1 r1) (eo::list_singleton_elim str.++ (seq.++ (seq.replace \
    \(eo::list_singleton_elim str.++ (seq.++ ts1 t1)) t1 r1) ss1)))\n\
    \str-replace-all-no-contains\tt1;s1;r1\t(= (seq.replace_all t1 s1 r1) \
    \t1)\n\
    \str-replace-all-empty\tt1;s1;r1\t(= (seq.replace_all t1 s1 r1) t1)\n\
    \str-replace-all-id\tt1;s1\t(= (seq.replace_all t1 s1 s1) t1)\n\
    \str-replace-all-self\tt1;s1\t(= (seq.replace_all t1 t1 s1) s1)\n\
    \str-replace-re-none\tt1;r1\t(= (str.replace_re t1 re.none r1) t1)\n\
    \str-replace-re-all-none\tt1;r1\t(= (str.replace_re_all t1 re.none r1) \
    \t1)\n\
    \str-len-concat-rec\ts1;s2;:s3\t(= (seq.len (seq.++ s1 s2 s3)) (+ \
    \(seq.len s1) (seq.len (eo::list_singleton_elim str.++ (seq.++ s2 \
    \s3)))))\n\
    \str-len-eq-zero-concat-rec\ts1;s2;:s3;(Seq @T0)\t(= (= (seq.len (seq.++ \
    \s1 s2 s3)) 0) (and (= s1 ($seq_empty (Seq @T0))) (= (seq.len \
    \(eo::list_singleton_elim str.++ (seq.++ s2 s3))) 0)))\n\
    \str-len-eq-zero-base\ts1;(Seq @T0)\t(= (= (seq.len s1) 0) (= s1 \
    \($seq_empty (Seq @T0))))\n\
    \str-indexof-self\tt1;n1;(Seq @T0)\t(= (seq.indexof t1 t1 n1) (eo::define \
    \((_let_1 ($seq_empty (Seq @T0)))) (seq.indexof _let_1 _let_1 n1)))\n\
    \str-indexof-no-contains\tt1;s1;n1\t(= (seq.indexof t1 s1 n1) -1)\n\
    \str-indexof-oob\tt1;s1;n1\t(= (seq.indexof t1 s1 n1) -1)\n\
    \str-indexof-oob2\tt1;s1;n1\t(= (seq.indexof t1 s1 n1) -1)\n\
    \str-indexof-contains-pre\tt1;:t2;s1;n1\t(= (seq.indexof (seq.++ t1 t2) \
    \s1 n1) (seq.indexof t1 s1 n1))\n\
    \str-indexof-contains-concat-pre\t:t1;t2;:t3;s1\t(= (seq.indexof (seq.++ \
    \t1 t2 s1 t3) t2 0) (seq.indexof (eo::list_singleton_elim str.++ (seq.++ \
    \t1 t2)) t2 0))\n\
    \str-indexof-find-emp\tt1;emp1;n1\t(= (seq.indexof t1 emp1 n1) n1)\n\
    \str-indexof-eq-irr\tt1;s1;r1;n1\t(= (= (seq.indexof t1 s1 n1) \
    \(seq.indexof r1 s1 n1)) true)\n\
    \str-indexof-re-none\tt1;n1\t(= (str.indexof_re t1 re.none n1) -1)\n\
    \str-indexof-re-emp-re\tt1;r1;n1\t(= (str.indexof_re t1 r1 n1) n1)\n\
    \str-to-lower-concat\ts1;s2;:s3\t(= (str.to_lower (str.++ s1 s2 s3)) \
    \(str.++ (str.to_lower s1) (str.to_lower (eo::list_singleton_elim str.++ \
    \(str.++ s2 s3)))))\n\
    \str-to-upper-concat\ts1;s2;:s3\t(= (str.to_upper (str.++ s1 s2 s3)) \
    \(str.++ (str.to_upper s1) (str.to_upper (eo::list_singleton_elim str.++ \
    \(str.++ s2 s3)))))\n\
    \str-to-lower-upper\ts1\t(= (str.to_lower (str.to_upper s1)) \
    \(str.to_lower s1))\n\
    \str-to-upper-lower\ts1\t(= (str.to_upper (str.to_lower s1)) \
    \(str.to_upper s1))\n\
    \str-to-lower-len\ts1\t(= (str.len (str.to_lower s1)) (str.len s1))\n\
    \str-to-upper-len\ts1\t(= (str.len (str.to_upper s1)) (str.len s1))\n\
    \str-to-lower-from-int\tn1\t(= (str.to_lower (str.from_int n1)) \
    \(str.from_int n1))\n\
    \str-to-upper-from-int\tn1\t(= (str.to_upper (str.from_int n1)) \
    \(str.from_int n1))\n\
    \str-to-int-concat-neg-one\t:s1;s2;:s3\t(= (str.to_int (str.++ s1 s2 s3)) \
    \-1)\n\
    \str-is-digit-elim\ts1\t(= (str.is_digit s1) (eo::define ((_let_1 \
    \(str.to_code s1))) (and (<= 48 _let_1) (<= _let_1 57))))\n\
    \str-leq-empty\ts1\t(= (str.<= \"\" s1) true)\n\
    \str-leq-empty-eq\ts1\t(= (str.<= s1 \"\") (= s1 \"\"))\n\
    \str-leq-concat-false\t:s1;t1;s2;:t2;:s3\t(= (str.<= (str.++ s1 t1 t2) \
    \(str.++ s1 s2 s3)) false)\n\
    \str-leq-concat-true\t:s1;t1;s2;:t2;:s3\t(= (str.<= (str.++ s1 t1 t2) \
    \(str.++ s1 s2 s3)) true)\n\
    \str-leq-concat-base-1\tt1;:t2;s1\t(= (str.<= (str.++ t1 t2) s1) (str.<= \
    \t1 s1))\n\
    \str-leq-concat-base-2\tt1;s1;:s2\t(= (str.<= t1 (str.++ s1 s2)) (str.<= \
    \t1 s1))\n\
    \str-lt-elim\ts1;t1\t(= (str.< s1 t1) (and (not (= s1 t1)) (str.<= s1 \
    \t1)))\n\
    \str-from-int-no-ctn-nondigit\tn1;s1\t(= (str.contains (str.from_int n1) \
    \s1) false)\n\
    \str-substr-ctn-contra\tt1;s1;n1;m1\t(= (seq.contains (seq.extract t1 n1 \
    \m1) s1) false)\n\
    \str-substr-ctn\ts1;n1;m1\t(= (seq.contains s1 (seq.extract s1 n1 m1)) \
    \true)\n\
    \str-replace-dual-ctn\ts1;t1;r1;u1\t(= (seq.contains (seq.replace s1 t1 \
    \r1) u1) true)\n\
    \str-replace-dual-ctn-false\ts1;t1;r1;u1\t(= (seq.contains s1 \
    \(seq.replace t1 r1 u1)) false)\n\
    \str-replace-self-ctn-simp\ts1;t1\t(= (seq.contains s1 (seq.replace t1 s1 \
    \t1)) (seq.contains s1 t1))\n\
    \str-replace-emp-ctn-src\ts1;t1;emp1\t(= (seq.contains s1 (seq.replace \
    \emp1 s1 t1)) (= emp1 (seq.replace emp1 s1 t1)))\n\
    \str-substr-char-start-eq-len\tx1;n1;(Seq @T0)\t(= (seq.extract x1 n1 n1) \
    \($seq_empty (Seq @T0)))\n\
    \str-contains-repl-char\tx1;y1;z1;w1\t(= (seq.contains (seq.replace x1 y1 \
    \z1) w1) (or (seq.contains x1 w1) (and (seq.contains x1 y1) (seq.contains \
    \z1 w1))))\n\
    \str-contains-repl-self-tgt-char\tx1;y1;w1\t(= (seq.contains (seq.replace \
    \x1 y1 x1) w1) (seq.contains x1 w1))\n\
    \str-contains-repl-self\tx1;y1\t(= (seq.contains (seq.replace x1 y1 x1) \
    \y1) (seq.contains x1 y1))\n\
    \str-contains-repl-tgt\tx1;y1;z1\t(= (seq.contains (seq.replace x1 y1 z1) \
    \z1) (or (seq.contains x1 y1) (seq.contains x1 z1)))\n\
    \str-repl-repl-len-id\tx1;y1\t(= (seq.replace x1 y1 x1) x1)\n\
    \str-repl-repl-src-tgt-no-ctn\tx1;y1;z1;w1\t(= (seq.replace x1 w1 \
    \(seq.replace z1 x1 y1)) (seq.replace x1 w1 z1))\n\
    \str-repl-repl-tgt-self\tx1;y1\t(= (seq.replace x1 y1 (seq.replace y1 x1 \
    \y1)) x1)\n\
    \str-repl-repl-tgt-no-ctn\tx1;y1;z1;w1\t(= (seq.replace x1 y1 \
    \(seq.replace y1 z1 w1)) x1)\n\
    \str-repl-repl-src-self\tx1;y1;z1\t(= (seq.replace x1 (seq.replace y1 x1 \
    \y1) z1) (seq.replace x1 y1 z1))\n\
    \str-repl-repl-src-inv-no-ctn1\tx1;y1;z1\t(= (seq.replace x1 (seq.replace \
    \y1 x1 z1) y1) (seq.replace x1 y1 y1))\n\
    \str-repl-repl-src-inv-no-ctn2\tx1;y1;z1\t(= (seq.replace x1 (seq.replace \
    \y1 x1 z1) x1) (seq.replace x1 y1 x1))\n\
    \str-repl-repl-src-inv-no-ctn3\tx1;y1;z1;w1;u1\t(= (seq.replace x1 \
    \(seq.replace y1 z1 w1) u1) (seq.replace x1 y1 u1))\n\
    \str-repl-repl-dual-self\tx1;y1\t(= (seq.replace x1 (seq.replace x1 y1 \
    \x1) x1) x1)\n\
    \str-repl-repl-dual-ite1\tx1;y1;z1;w1\t(= (seq.replace x1 (seq.replace x1 \
    \y1 z1) w1) (ite (seq.contains x1 y1) x1 w1))\n\
    \str-repl-repl-dual-ite2\tx1;y1;z1;w1\t(= (seq.replace x1 (seq.replace x1 \
    \y1 z1) w1) (ite (seq.contains x1 y1) x1 w1))\n\
    \str-repl-repl-lookahead-id-simp\ty1;z1;w1\t(= (seq.replace (seq.replace \
    \y1 w1 y1) y1 z1) (seq.replace (seq.replace y1 w1 z1) y1 z1))\n\
    \re-all-elim\t\t(= re.all (re.* re.allchar))\n\
    \re-opt-elim\tx1\t(= (re.opt x1) (re.union (str.to_re \"\") x1))\n\
    \re-diff-elim\tx1;y1\t(= (re.diff x1 y1) (re.inter x1 (re.comp y1)))\n\
    \re-plus-elim\tx1\t(= (re.+ x1) (re.++ x1 (re.* x1)))\n\
    \re-repeat-elim\tn1;x1\t(= (re.^ n1 x1) (re.loop n1 n1 x1))\n\
    \re-concat-star-swap\t:xs1;r1;:ys1\t(= (re.++ xs1 (re.* r1) r1 ys1) \
    \(re.++ xs1 r1 (re.* r1) ys1))\n\
    \re-concat-star-repeat\t:xs1;r1;:ys1\t(= (eo::define ((_let_1 (re.* r1))) \
    \(re.++ xs1 _let_1 _let_1 ys1)) (eo::list_singleton_elim re.++ (re.++ xs1 \
    \(re.* r1) ys1)))\n\
    \re-concat-star-subsume1\t:xs1;r1;:ys1\t(= (re.++ xs1 (re.* r1) (re.* \
    \re.allchar) ys1) (eo::list_singleton_elim re.++ (re.++ xs1 (re.* \
    \re.allchar) ys1)))\n\
    \re-concat-star-subsume2\t:xs1;r1;:ys1\t(= (re.++ xs1 (re.* re.allchar) \
    \(re.* r1) ys1) (eo::list_singleton_elim re.++ (re.++ xs1 (re.* \
    \re.allchar) ys1)))\n\
    \re-concat-merge\t:xs1;s1;t1;:ys1\t(= (re.++ xs1 (str.to_re s1) \
    \(str.to_re t1) ys1) (eo::list_singleton_elim re.++ (re.++ xs1 (str.to_re \
    \(str.++ s1 t1)) ys1)))\n\
    \re-union-all\t:xs1;:ys1\t(= (re.union xs1 (re.* re.allchar) ys1) (re.* \
    \re.allchar))\n\
    \re-union-const-elim\tr1;s1\t(= (re.union (str.to_re s1) r1) r1)\n\
    \re-inter-all\t:xs1;:ys1\t(= (re.inter xs1 (re.* re.allchar) ys1) \
    \(eo::list_singleton_elim re.inter (re.inter xs1 ys1)))\n\
    \re-star-none\t\t(= (re.* re.none) (str.to_re \"\"))\n\
    \re-star-emp\t\t(= (re.* (str.to_re \"\")) (str.to_re \"\"))\n\
    \re-star-star\tx1\t(= (re.* (re.* x1)) (re.* x1))\n\
    \re-range-refl\ts1\t(= (re.range s1 s1) (str.to_re s1))\n\
    \re-range-emp\ts1;t1\t(= (re.range s1 t1) re.none)\n\
    \re-range-non-singleton-1\ts1;t1\t(= (re.range s1 t1) re.none)\n\
    \re-range-non-singleton-2\ts1;t1\t(= (re.range s1 t1) re.none)\n\
    \re-star-union-char\t:x1;:y1\t(= (re.* (re.union x1 re.allchar y1)) (re.* \
    \re.allchar))\n\
    \re-star-union-drop-emp\t:x1;:y1\t(= (re.* (re.union x1 (str.to_re \"\") \
    \y1)) (re.* (eo::list_singleton_elim re.union (re.union x1 y1))))\n\
    \re-loop-neg\tn1;m1;r1\t(= (re.loop n1 m1 r1) re.none)\n\
    \re-inter-cstring\tx1;:ys1;s1\t(= (re.inter (str.to_re s1) x1 ys1) \
    \(str.to_re s1))\n\
    \re-inter-cstring-neg\tx1;:ys1;s1\t(= (re.inter (str.to_re s1) x1 ys1) \
    \re.none)\n\
    \str-substr-len-include\ts1;:s2;n1;m1\t(= (seq.extract (seq.++ s1 s2) n1 \
    \m1) (seq.extract s1 n1 m1))\n\
    \str-substr-len-include-pre\ts1;s2;:s3;n1\t(= (seq.extract (seq.++ s1 s2 \
    \s3) 0 n1) (seq.++ s1 (seq.extract (eo::list_singleton_elim str.++ \
    \(seq.++ s2 s3)) 0 (- n1 (seq.len s1)))))\n\
    \str-substr-len-norm\ts1;n1;m1\t(= (seq.extract s1 n1 m1) (seq.extract s1 \
    \n1 (seq.len s1)))\n\
    \seq-len-rev\tx1\t(= (seq.len (seq.rev x1)) (seq.len x1))\n\
    \seq-rev-rev\tx1\t(= (seq.rev (seq.rev x1)) x1)\n\
    \seq-rev-concat\tx1;:y1;z1\t(= (seq.rev (seq.++ x1 y1 z1)) (seq.++ \
    \(seq.rev z1) (seq.rev (eo::list_singleton_elim str.++ (seq.++ x1 \
    \y1)))))\n\
    \str-eq-repl-self-emp\tx1;y1;emp1\t(= (= (seq.replace x1 y1 x1) emp1) (= \
    \x1 emp1))\n\
    \str-eq-repl-no-change\tx1;y1;z1\t(= (= (seq.replace x1 y1 z1) x1) (not \
    \(seq.contains x1 y1)))\n\
    \str-eq-repl-tgt-eq-len\tx1;y1;z1\t(= (= (seq.replace x1 y1 z1) z1) (or \
    \(= x1 y1) (= x1 z1)))\n\
    \str-eq-repl-len-one-emp-prefix\tx1;y1;emp1\t(= (= (seq.replace x1 y1 \
    \emp1) emp1) (seq.prefixof x1 y1))\n\
    \str-eq-repl-emp-tgt-nemp\tx1;y1;z1;emp1\t(= (= (seq.replace x1 y1 z1) \
    \emp1) (and (= x1 emp1) (not (= y1 emp1))))\n\
    \str-eq-repl-nemp-src-emp\tx1;y1;z1;emp1\t(= (= (seq.replace emp1 x1 y1) \
    \z1) (and (= x1 emp1) (= y1 z1)))\n\
    \str-eq-repl-self-src\tx1;y1\t(= (= (seq.replace x1 y1 x1) y1) (= x1 \
    \y1))\n\
    \seq-len-unit\tx1\t(= (seq.len (seq.unit x1)) 1)\n\
    \seq-nth-unit\tx1\t(= (seq.nth (seq.unit x1) 0) x1)\n\
    \seq-rev-unit\tx1\t(= (seq.rev (seq.unit x1)) (seq.unit x1))\n\
    \re-in-empty\tt1\t(= (str.in_re t1 re.none) false)\n\
    \re-in-sigma\tt1\t(= (str.in_re t1 re.allchar) (= (str.len t1) 1))\n\
    \re-in-sigma-star\tt1\t(= (str.in_re t1 (re.* re.allchar)) true)\n\
    \re-in-cstring\tt1;s1\t(= (str.in_re t1 (str.to_re s1)) (= t1 s1))\n\
    \re-in-comp\tt1;r1\t(= (str.in_re t1 (re.comp r1)) (not (str.in_re t1 \
    \r1)))\n\
    \str-in-re-union-elim\ts1;r1;r2;:rs1\t(= (str.in_re s1 (re.union r1 r2 \
    \rs1)) (or (str.in_re s1 r1) (str.in_re s1 (eo::list_singleton_elim \
    \re.union (re.union r2 rs1)))))\n\
    \str-in-re-inter-elim\ts1;r1;r2;:rs1\t(= (str.in_re s1 (re.inter r1 r2 \
    \rs1)) (and (str.in_re s1 r1) (str.in_re s1 (eo::list_singleton_elim \
    \re.inter (re.inter r2 rs1)))))\n\
    \str-in-re-range-elim\ts1;c1;c2\t(= (str.in_re s1 (re.range c1 c2)) \
    \(eo::define ((_let_1 (str.to_code s1))) (and (<= (str.to_code c1) \
    \_let_1) (<= _let_1 (str.to_code c2)))))\n\
    \str-in-re-contains\tt1;s1\t(= (eo::define ((_let_1 (re.* re.allchar))) \
    \(str.in_re t1 (re.++ _let_1 (str.to_re s1) _let_1))) (str.contains t1 \
    \s1))\n\
    \str-in-re-from-int-nemp-dig-range\tn1\t(= (eo::define ((_let_1 (re.range \
    \\"0\" \"9\"))) (str.in_re (str.from_int n1) (re.++ _let_1 (re.* \
    \_let_1)))) true)\n\
    \str-in-re-from-int-dig-range\tn1\t(= (str.in_re (str.from_int n1) (re.* \
    \(re.range \"0\" \"9\"))) true)\n\
    \eq-refl\tt1\t(= (= t1 t1) true)\n\
    \eq-symm\tt1;s1\t(= (= t1 s1) (= s1 t1))\n\
    \eq-cond-deq\tt1;s1;r1\t(= (= (= t1 s1) (= t1 r1)) (and (not (= t1 s1)) \
    \(not (= t1 r1))))\n\
    \eq-ite-lift\tC1;t1;s1;r1\t(= (= (ite C1 t1 s1) r1) (ite C1 (= t1 r1) (= \
    \s1 r1)))\n\
    \distinct-binary-elim\tt1;s1\t(= (distinct t1 s1) (not (= t1 s1)))\n\
    \uf-bv2nat-int2bv\tw1;t1\t(= (int_to_bv w1 (ubv_to_int t1)) t1)\n\
    \uf-bv2nat-int2bv-extend\tw1;t1;n1\t(= (int_to_bv w1 (ubv_to_int t1)) \
    \(concat (@bv 0 n1) t1))\n\
    \uf-bv2nat-int2bv-extract\tw1;t1;wm1\t(= (int_to_bv w1 (ubv_to_int t1)) \
    \(extract wm1 0 t1))\n\
    \uf-int2bv-bv2nat\tw1;t1\t(= (ubv_to_int (int_to_bv w1 t1)) (mod_total t1 \
    \(int.pow2 w1)))\n\
    \uf-bv2nat-geq-elim\tx1;n1;w1\t(= (>= (ubv_to_int x1) n1) (ite (>= n1 \
    \(int.pow2 w1)) false (ite (< n1 0) true (bvuge x1 (int_to_bv w1 n1)))))\n\
    \uf-int2bv-bvult-equiv\tt1;s1\t(= (bvult t1 s1) (< (ubv_to_int t1) \
    \(ubv_to_int s1)))\n\
    \uf-int2bv-bvule-equiv\tt1;s1\t(= (bvule t1 s1) (<= (ubv_to_int t1) \
    \(ubv_to_int s1)))\n\
    \uf-sbv-to-int-elim\tt1;wm1;n1\t(= (sbv_to_int t1) (eo::define ((_let_1 \
    \(ubv_to_int t1))) (ite (= (extract wm1 wm1 t1) (@bv 0 1)) _let_1 (- \
    \_let_1 n1))))\n\
    \"

    fun arg pattern =
      if String.isPrefix ":" pattern then
        (String.extract (pattern, 1, NONE), true)
      else (pattern, false)

    fun rule line : rule =
      let
        val fields = String.fields (fn c => c = #"\t") line
      in
        {name = List.nth (fields, 0),
         args = List.map arg
                  (String.tokens (fn c => c = #";") (List.nth (fields, 1))),
         conclusion = List.nth (fields, 2)}
      end
  in
    fun rules () : rule list =
      List.map rule (String.tokens (fn c => c = #"\n") table)
  end

end
