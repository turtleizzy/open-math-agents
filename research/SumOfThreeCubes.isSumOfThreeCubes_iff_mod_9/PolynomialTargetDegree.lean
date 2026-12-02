import PairSumFields

/-! Degree restrictions for polynomial parametrizations of a fixed target
which is not a rational cube. These restrict attempts to construct
integral points by a polynomial family. -/

namespace ThreeCubesResearch.PolynomialTargetDegree

open Polynomial PairSumFields

theorem pair_sum {n : ℚ} (hn : ∀ q : ℚ, q^3≠n) {a b c : ℚ[X]}
    (h : a^3+b^3+c^3=C n) : 3 ∣ (a+b).natDegree :=
  pair_degree (d:=1) hn (by simpa using h) (dvd_refl _) isCoprime_one_right

private theorem degree_bound (a b c : ℚ[X]) (N : ℕ) (hab : (a+b).natDegree≤N)
    (hbc : (b+c).natDegree≤N) (hca : (c+a).natDegree≤N) : a.natDegree≤N := by
  have hcoef : IsUnit (2:ℚ) := by norm_num
  calc
    a.natDegree = (C (2:ℚ)*a).natDegree := (natDegree_C_mul_of_isUnit hcoef a).symm
    _ = ((a+b)+(c+a)-(b+c)).natDegree := by congr 1; rw [show C (2:ℚ)=(2:ℚ[X]) from map_ofNat _ 2]; ring
    _ ≤ N := by simpa only [max_self] using natDegree_sub_le_of_le (natDegree_add_le_of_le hab hca) hbc

theorem maximum {n : ℚ} (hn : ∀ q : ℚ, q^3≠n) {a b c : ℚ[X]}
    (h : a^3+b^3+c^3=C n) : 3 ∣ max (max a.natDegree b.natDegree) c.natDegree := by
  let N := max (max (a+b).natDegree (b+c).natDegree) (c+a).natDegree
  let M := max (max a.natDegree b.natDegree) c.natDegree
  have A : a.natDegree≤M := le_trans (le_max_left ..) (le_max_left ..)
  have B : b.natDegree≤M := le_trans (le_max_right ..) (le_max_left ..)
  have C' : c.natDegree≤M := le_max_right ..
  have ab : (a+b).natDegree≤N := le_trans (le_max_left ..) (le_max_left ..)
  have bc : (b+c).natDegree≤N := le_trans (le_max_right ..) (le_max_left ..)
  have ca : (c+a).natDegree≤N := le_max_right ..
  have plus {p q : ℚ[X]} (hp : p.natDegree≤M) (hq : q.natDegree≤M) : (p+q).natDegree≤M := by
    simpa only [max_self] using natDegree_add_le_of_le hp hq
  have he : M=N := le_antisymm (max_le (max_le (degree_bound a b c N ab bc ca)
    (degree_bound b c a N bc ca ab)) (degree_bound c a b N ca ab bc))
    (max_le (max_le (plus A B) (plus B C')) (plus C' A))
  change 3 ∣ M
  rw [he]
  have dv {x y : ℕ} (hx : 3∣x) (hy : 3∣y) : 3∣max x y := by
    rcases le_total x y with e | e
    · simpa [max_eq_right e] using hy
    · simpa [max_eq_left e] using hx
  exact dv (dv (pair_sum hn h) (pair_sum (a:=b) (b:=c) (c:=a) hn (by linear_combination h)))
    (pair_sum (a:=c) (b:=a) (c:=b) hn (by linear_combination h))

private theorem constant_pair {n : ℚ} (hcube : ∀ t : ℚ, t^3≠n)
    (htwice : ∀ t : ℚ, 2*t^3≠n) {a b c : ℚ[X]} (h : a^3+b^3+c^3=C n)
    (hab : (a+b).natDegree=0) : a.natDegree=0 ∧ b.natDegree=0 ∧ c.natDegree=0 := by
  obtain ⟨s,hs⟩ := natDegree_eq_zero.mp hab
  have hs0 : s≠0 := by
    intro e
    have ha : a+b=0 := by simpa [e] using hs.symm
    have hn : c^3=C n := by linear_combination h-(a^2-a*b+b^2)*ha
    exact hcube (c.eval 0) (by simpa using congrArg (eval 0) hn)
  have hw : s^3-4*n≠0 := by intro e; apply htwice (s/2); linear_combination e/4
  let V := a-b
  have eqn : C (3*s)*V^2+C (4:ℚ)*c^3=C (4*n-s^3) := by
    simp only [map_sub,map_mul,map_pow,map_ofNat,hs,V]
    linear_combination 4*h
  have degpow {m : ℕ} (hm : 0 < m) {f : ℚ[X]} {k v : ℚ} (hk : k≠0)
      (e : C k*f^m=C v) : f.natDegree=0 := by
    have ed := congrArg natDegree e
    rw [natDegree_C_mul_of_isUnit hk.isUnit,natDegree_pow,natDegree_C] at ed
    exact (Nat.mul_eq_zero.mp ed).resolve_left hm.ne'
  have hconst : V.natDegree=0 ∧ c.natDegree=0 := by
    by_cases hV : V=0
    · refine ⟨by simp [hV],degpow (v:=4*n-s^3) (by decide : 0<3) (by norm_num : (4:ℚ)≠0) ?_⟩
      simpa [hV] using eqn
    by_cases hC : c=0
    · refine ⟨degpow (k:=3*s) (v:=4*n-s^3) (by decide : 0<2) (mul_ne_zero (by norm_num) hs0) ?_,by simp [hC]⟩
      simpa [hC] using eqn
    have eq' : C (s^3-4*n)*(1:ℚ[X])^6+C (3*s)*V^2+C (4:ℚ)*c^3=0 := by
      simp only [one_pow,mul_one,map_sub,map_mul,map_pow] at eqn ⊢
      linear_combination eqn
    exact (Polynomial.flt_catalan (p:=6) (q:=2) (r:=3) (by decide) (by decide) (by decide)
      (by decide) (by norm_num : (6:ℚ)≠0) (by norm_num) (by norm_num)
      one_ne_zero hV hC isCoprime_one_left hw (mul_ne_zero (by norm_num) hs0) (by norm_num) eq').2
  obtain ⟨v,hv⟩ := natDegree_eq_zero.mp hconst.1
  have A : C (2:ℚ)*a=C (s+v) := by
    rw [map_add,hs,hv]; change C (2:ℚ)*a=a+b+(a-b)
    rw [map_ofNat]; ring
  have B : C (2:ℚ)*b=C (s-v) := by
    rw [map_sub,hs,hv]; change C (2:ℚ)*b=a+b-(a-b)
    rw [map_ofNat]; ring
  obtain ⟨ha',hb'⟩ : a.natDegree=0 ∧ b.natDegree=0 := by
    constructor
    · simpa only [natDegree_C_mul_of_isUnit (by norm_num : IsUnit (2:ℚ)),natDegree_C] using congrArg natDegree A
    · simpa only [natDegree_C_mul_of_isUnit (by norm_num : IsUnit (2:ℚ)),natDegree_C] using congrArg natDegree B
  exact ⟨ha',hb',hconst.2⟩

private theorem leading_cubes {a b c : ℚ} (h : a^3+b^3+c^3=0) :
    a+b=0 ∨ b+c=0 ∨ c+a=0 := by
  have two {x y : ℚ} (eqn : x^3+y^3=0) : x+y=0 := by
    have he : x=-y := (show Odd 3 by decide).pow_injective (by linear_combination eqn)
    simp [he]
  by_cases ha : a=0
  · exact Or.inr (Or.inl (two (by simpa [ha] using h)))
  by_cases hb : b=0
  · exact Or.inr (Or.inr (two (by rw [hb] at h; linear_combination h)))
  by_cases hc : c=0
  · exact Or.inl (two (by simpa [hc] using h))
  exact ((fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) a b (-c) ha hb (neg_ne_zero.mpr hc)
    (by linear_combination h)).elim

/-- A nonconstant polynomial representation of degree at most five forces
the target to be a cube or twice a cube in the rationals. -/
theorem small_degree {n : ℚ} (hn : ∀ t : ℚ, t^3≠n) (ht : ∀ t : ℚ, 2*t^3≠n)
    {a b c : ℚ[X]} (h : a^3+b^3+c^3=C n)
    (low : max (max a.natDegree b.natDegree) c.natDegree≤5) :
    a.natDegree=0 ∧ b.natDegree=0 ∧ c.natDegree=0 := by
  have hd := maximum hn h
  have hm : max (max a.natDegree b.natDegree) c.natDegree≤3 := by omega
  have lead (f : ℚ[X]) (hf : f.natDegree≤3) : (f^3).coeff 9=(f.coeff 3)^3 := by
    by_cases he : f.natDegree=3
    · have ep : (f^3).natDegree=9 := by rw [natDegree_pow,he]
      rw [← ep,coeff_natDegree,leadingCoeff_pow,← he,coeff_natDegree]
    · have hlt : f.natDegree<3 := by omega
      rw [coeff_eq_zero_of_natDegree_lt (p:=f^3) (by rw [natDegree_pow]; omega),
        coeff_eq_zero_of_natDegree_lt hlt]; norm_num
  have ha : a.natDegree≤3 := by omega
  have hb : b.natDegree≤3 := by omega
  have hc : c.natDegree≤3 := by omega
  have e := congrArg (fun p : ℚ[X] => p.coeff 9) h
  simp only [coeff_add,lead _ ha,lead _ hb,lead _ hc,coeff_C] at e
  have vanish {f g k : ℚ[X]} (heq : f^3+g^3+k^3=C n) (hf : f.natDegree≤3)
      (hg : g.natDegree≤3) (zero : f.coeff 3+g.coeff 3=0) : (f+g).natDegree=0 := by
    have dv := pair_sum hn heq
    have ub : (f+g).natDegree≤3 := by simpa only [max_self] using natDegree_add_le_of_le hf hg
    by_contra! bad
    have eq3 : (f+g).natDegree=3 := by omega
    have coeff : (f+g).coeff 3≠0 := by
      rw [← eq3,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (by rintro he; simp [he] at eq3)
    exact coeff (by rwa [coeff_add])
  rcases leading_cubes (by simpa using e) with ab | bc | ca
  · exact constant_pair hn ht h (vanish h ha hb ab)
  · have h' : b^3+c^3+a^3=C n := by linear_combination h
    obtain ⟨hb',hc',ha'⟩ := constant_pair hn ht h' (vanish h' hb hc bc)
    exact ⟨ha',hb',hc'⟩
  · have h' : c^3+a^3+b^3=C n := by linear_combination h
    obtain ⟨hc',ha',hb'⟩ := constant_pair hn ht h' (vanish h' hc ha ca)
    exact ⟨ha',hb',hc'⟩

end ThreeCubesResearch.PolynomialTargetDegree
