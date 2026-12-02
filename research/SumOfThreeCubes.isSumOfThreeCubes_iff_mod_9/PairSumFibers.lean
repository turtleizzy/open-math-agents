import LocalSolutions
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-! Locally soluble fibers with a fixed signed prime as the sum of two
coordinates. An elementary finite-field power sum supplies affine points
on all the smooth reductions without a Hasse bound. -/

namespace ThreeCubesResearch.PairSumFibers
open Finset Polynomial

private theorem only_multiple {N v : ℕ} (hv : 0<v) (hv' : v<2*N) (h : N∣v) : v=N := by
  obtain ⟨k,rfl⟩ := h
  have hk : k<2 := by
    by_contra! hh
    exact (not_le_of_gt hv') (by simpa [mul_comm] using Nat.mul_le_mul_left N hh)
  interval_cases k <;> simp_all

theorem finite_mordell {p : ℕ} [Fact p.Prime] (hp : 5≤p) (b : ZMod p) :
    ∃ x y : ZMod p, y^2=x^3+b ∧ (x≠0 ∨ y≠0) := by
  by_cases hb : b=0
  · exact ⟨1,1,by simp [hb],Or.inl one_ne_zero⟩
  have prime : p.Prime := Fact.out
  by_cases small : p<11
  · have tab5 : ∀ b : ZMod 5, ∃ x y : ZMod 5, y^2=x^3+b ∧ (x≠0 ∨ y≠0) := by decide +kernel
    have tab7 : ∀ b : ZMod 7, ∃ x y : ZMod 7, y^2=x^3+b ∧ (x≠0 ∨ y≠0) := by decide +kernel
    interval_cases p <;> first | exact tab5 _ | exact tab7 _ | norm_num at prime
  have ph : 11≤p := by omega
  let m := p/2
  let j := (p-2)/3
  let h := (p-1)-3*j
  have jm : j ≤ m := by dsimp [j,m]; omega
  have pos : 0<h := by dsimp [h,j]; omega
  have hl : h<p-1 := by dsimp [h,j]; omega
  have hj : h+3*j=p-1 := by dsimp [h,j]; omega
  have unique {i : ℕ} (hi : i ≤ m) (hd : p-1∣h+3*i) : i=j := by
    have := only_multiple (by omega : 0<h+3*i) (show h+3*i<2*(p-1) by dsimp [h,j,m] at *; omega) hd
    omega
  have s (k : ℕ) : (∑ x : (ZMod p)ˣ, (x:ZMod p)^k)=if p-1∣k then -1 else 0 := by
    simpa [ZMod.card] using FiniteField.sum_pow_units (ZMod p) k
  by_contra! fail
  have nonsquare (x : ZMod p) : ¬IsSquare (x^3+b) := by
    obtain hx | hx := eq_or_ne x 0
    · subst x
      rintro ⟨y,hy⟩
      have hy' : y≠0 := by intro yz; simp [yz] at hy; contradiction
      exact hy' (fail 0 y (by simpa [sq] using hy.symm)).2
    rintro ⟨y,hy⟩
    exact hx (fail x y (by simpa [sq] using hy.symm)).1
  have poweq (x : ZMod p) : (x^3+b)^m = -1 := by
    have hz : x^3+b≠0 := by intro e; exact nonsquare x (e ▸ IsSquare.zero)
    exact (ZMod.pow_div_two_eq_neg_one_or_one p hz).resolve_left (fun e => nonsquare _ ((ZMod.euler_criterion p hz).2 e))
  let c (i : ℕ) : ZMod p := b^(m-i)*(m.choose i : ℕ)
  have expand (x : ZMod p) : x^h*(x^3+b)^m = ∑ i ∈ range (m+1), x^(h+3*i)*c i := by
    rw [add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [c,pow_add,pow_mul]
    ring
  have sum : (∑ x : (ZMod p)ˣ, (x:ZMod p)^h*((x:ZMod p)^3+b)^m)=0 := by
    simp_rw [poweq,mul_neg,mul_one,Finset.sum_neg_distrib,s h,if_neg (Nat.not_dvd_of_pos_of_lt pos hl),neg_zero]
  simp_rw [expand] at sum
  rw [Finset.sum_comm] at sum
  simp_rw [← Finset.sum_mul,s] at sum
  rw [Finset.sum_eq_single j] at sum
  · rw [hj,if_pos (dvd_refl _),neg_one_mul,neg_eq_zero] at sum
    have chooseNe : (m.choose j:ZMod p)≠0 := by
      intro hn
      exact (prime.coprime_iff_not_dvd.1 (prime.coprime_choose_of_lt (by dsimp [m]; omega) jm))
        ((CharP.cast_eq_zero_iff (ZMod p) p _).1 hn)
    exact mul_ne_zero (pow_ne_zero _ hb) chooseNe sum
  · intro i hi hij
    rw [if_neg (fun e => hij (unique (by simpa using hi) e)),zero_mul]
  · simp [Nat.lt_succ_of_le jm]

theorem good_reduction {p : ℕ} [Fact p.Prime] (hp : 5≤p) (n d : ZMod p) (hd : d≠0) :
    ∃ x z : ZMod p, x^3+(d-x)^3+z^3=n ∧ (3*z^2≠0 ∨ 3*d*(2*x-d)≠0) := by
  have nz (a : ℕ) (h : 0<a) (h' : a<p) : (a : ZMod p)≠0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt h h') ((CharP.cast_eq_zero_iff (ZMod p) p a).1 e)
  have h2 : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have h3 : (3:ZMod p)≠0 := nz 3 (by decide) (by omega)
  have h12 : (12:ZMod p)≠0 := by rw [show (12:ZMod p)=3*2^2 by ring]; exact mul_ne_zero h3 (pow_ne_zero _ h2)
  have h36 : (36:ZMod p)≠0 := by rw [show (36:ZMod p)=3*12 by ring]; exact mul_ne_zero h3 h12
  obtain ⟨X,Y,e,hxy⟩ := finite_mordell hp (432*d^3*(4*n-d^3))
  let z := -X/(12*d)
  let x := (d+Y/(36*d^2))/2
  have ez : X= -12*d*z := by dsimp [z]; field_simp
  have ex : Y=36*d^2*(2*x-d) := by dsimp [x]; field_simp; ring
  rw [ez,ex] at e hxy
  refine ⟨x,z,?_,?_⟩
  · have c : (1728:ZMod p)≠0 := by rw [show (1728:ZMod p)=12^3 by ring]; exact pow_ne_zero _ h12
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (1728:ZMod p)*d^3*(x^3+(d-x)^3+z^3-n)=0 by linear_combination e)).resolve_left
    exact mul_ne_zero c (pow_ne_zero _ hd)
  · rcases hxy with h|h
    · exact Or.inl (mul_ne_zero h3 (pow_ne_zero _ (right_ne_zero_of_mul h)))
    · exact Or.inr (mul_ne_zero (mul_ne_zero h3 hd) (right_ne_zero_of_mul h))

theorem hensel_simple {p : ℕ} [Fact p.Prime] (F : ℤ[X]) (a : ℤ)
    (hz : ((F.eval a:ℤ):ZMod p)=0) (hu : ((F.derivative.eval a:ℤ):ZMod p)≠0) :
    ∃ t : ℤ_[p], F.aeval t=0 ∧ PadicInt.toZMod t=a := by
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using (Fact.out : p.Prime))
  have hc := (pp.coprime_iff_not_dvd.2 (fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h))).symm
  have ev (G : ℤ[X]) : G.aeval (a:ℤ_[p])=((G.eval a:ℤ):ℤ_[p]) := by
    exact Polynomial.eval₂_hom (Int.castRingHom ℤ_[p]) a
  have he : ‖F.aeval (a:ℤ_[p])‖ < ‖F.derivative.aeval (a:ℤ_[p])‖^2 := by
    rw [ev,ev,PadicInt.norm_intCast_eq_one_iff.2 hc,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz)
  obtain ⟨t,ht,close,_⟩ := hensels_lemma he
  rw [ev,PadicInt.norm_intCast_eq_one_iff.2 hc] at close
  obtain ⟨b,hb⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 close
  have origin := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hb
  exact ⟨t,ht,by simpa [sub_eq_zero] using origin⟩

/-- A smooth residue class on the fixed pair-sum fiber lifts integrally. -/
theorem lift_fiber_residue {p : ℕ} [Fact p.Prime] (n d : ℤ) (x z : ZMod p)
    (h : x^3+((d:ZMod p)-x)^3+z^3=n)
    (hs : 3*z^2≠0 ∨ 3*(d:ZMod p)*(2*x-d)≠0) :
    ∃ X Z : ℤ_[p], X^3+((d:ℤ_[p])-X)^3+Z^3=n ∧ PadicInt.toZMod X=x ∧ PadicInt.toZMod Z=z := by
  let a : ℤ := x.val
  let b : ℤ := z.val
  have ax : (a:ZMod p)=x := by simp [a]
  have bz : (b:ZMod p)=z := by simp [b]
  rw [← ax,← bz] at h
  rcases hs with hu|hu
  · let f : ℤ[X] := C (a^3+(d-a)^3-n)+X^3
    obtain ⟨t,e,rt⟩ := hensel_simple f b (by simp only [f,eval_C,eval_pow,eval_X,eval_add,Int.cast_add,Int.cast_sub,Int.cast_pow]; linear_combination h)
      (by
        have e : f.derivative.eval b=3*b^2 := by
          simp only [f,derivative_add,derivative_C,zero_add,derivative_X_pow]; simp
        rw [e,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,bz]; exact hu)
    exact ⟨a,t,by simp [f] at e; linear_combination e,by simpa using ax,rt.trans bz⟩
  · let f : ℤ[X] := X^3+(C d-X)^3+C (b^3-n)
    obtain ⟨t,e,rt⟩ := hensel_simple f a (by simp only [f,eval_C,eval_pow,eval_X,eval_add,eval_sub,Int.cast_add,Int.cast_sub,Int.cast_pow]; linear_combination h) (by
      intro he
      apply hu
      have e : f.derivative.eval a=3*a^2-3*(d-a)^2 := by
        simp only [f,derivative_add,derivative_C,add_zero,derivative_pow,derivative_sub,
          derivative_X,zero_sub,eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_C]
        simp; ring
      rw [e,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,
        Int.cast_sub,Int.cast_ofNat,ax] at he
      linear_combination he)
    exact ⟨t,b,by simp [f] at e; linear_combination e,rt.trans ax,by simpa using bz⟩

theorem lift_fiber {p : ℕ} [Fact p.Prime] (n d : ℤ) (x z : ZMod p)
    (h : x^3+((d:ZMod p)-x)^3+z^3=n)
    (hs : 3*z^2≠0 ∨ 3*(d:ZMod p)*(2*x-d)≠0) :
    ∃ X Z : ℤ_[p], X^3+((d:ℤ_[p])-X)^3+Z^3=n := by
  obtain ⟨X,Z,e,_⟩ := lift_fiber_residue n d x z h hs
  exact ⟨X,Z,e⟩

private theorem unit_two : ∀ a : ZMod 2, a≠0 → a=1 := by decide
private theorem smooth_two : ∀ N : ZMod 2, ∃ x z : ZMod 2,
    x^3+(1-x)^3+z^3=N ∧ (3*z^2≠0 ∨ 3*1*(2*x-1)≠0) := by decide

theorem three_lift (N c : ℤ) (hc : ¬3∣c) (hn : 27 ∣ c^3-N) :
    ∃ z : ℤ_[3], z^3=N := by
  let f : ℤ[X] := X^3-C N
  have hr : ‖((c^3-N:ℤ):ℤ_[3])‖ ≤ (3:ℝ)^(-(3:ℕ):ℤ) :=
    PadicInt.norm_int_le_pow_iff_dvd.2 (by simpa using hn)
  have hC : ‖(c:ℤ_[3])‖=1 := PadicInt.norm_intCast_eq_one_iff.2
    (((show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.2 hc).symm)
  have e1 : f.aeval (c:ℤ_[3])=((c^3-N:ℤ):ℤ_[3]) := by simp [f]
  have e2 : f.derivative.aeval (c:ℤ_[3])=3*(c:ℤ_[3])^2 := by
    simp only [f,derivative_sub,derivative_C,sub_zero,derivative_X_pow]
    have h3 : aeval (c:ℤ_[3]) (3:ℤ[X])=(3:ℤ_[3]) := map_ofNat _ _
    norm_num [h3]
  have hp3 : ‖(3:ℤ_[3])‖=(3:ℝ)⁻¹ := PadicInt.norm_p
  have he : ‖f.aeval (c:ℤ_[3])‖ < ‖f.derivative.aeval (c:ℤ_[3])‖^2 := by
    rw [e1,e2,norm_mul,norm_pow,hC,one_pow,mul_one,hp3]
    norm_num at hr ⊢
    linarith
  obtain ⟨z,hz,_⟩ := hensels_lemma he
  exact ⟨z,sub_eq_zero.mp (by simpa [f] using hz)⟩

def signed (s : Bool) (p : ℤ) : ℤ := if s then p else -p

private theorem choose_three (n : ℤ) (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    ∃ s : Bool, ∀ r : ℤ, r ≡ -1 [ZMOD 27] →
      ∃ X Z : ℤ_[3], X^3+(((signed s r:ℤ):ℤ_[3])-X)^3+Z^3=n := by
  have tab : ∀ i : Fin 27, i.val%9≠4 → i.val%9≠5 →
      ∃ (s : Bool) (a : Fin 3) (c : Fin 9), c.val%3≠0 ∧
        (a.val:ZMod 27)^3+((signed s (-1):ℤ) - a.val : ZMod 27)^3+(c.val:ZMod 27)^3=i.val := by
    decide +kernel
  let i : Fin 27 := ⟨(n%27).toNat,by omega⟩
  have hi : (i.val:ℤ)=n%27 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hn' : n%9≠4 ∧ n%9≠5 := by
    change ¬(n%9=4%9 ∨ n%9=5%9) at hn
    omega
  have hh : i.val%9≠4 ∧ i.val%9≠5 := by omega
  obtain ⟨s,a,c,hc,he⟩ := tab i hh.1 hh.2
  refine ⟨s,fun r hr => ?_⟩
  have hr' : (r:ZMod 27)=(-1:ℤ) := (ZMod.intCast_eq_intCast_iff _ _ _).2 hr
  have hd : ((signed s r:ℤ):ZMod 27)=(signed s (-1):ℤ) := by cases s <;> simp [signed,hr']
  have ieq : (i.val:ZMod 27)=(n:ZMod 27) := by
    rw [← Int.cast_natCast (R:=ZMod 27),hi]; exact ZMod.intCast_mod n 27
  let N := n-(a.val:ℤ)^3-(signed s r-a.val)^3
  obtain ⟨z,hz⟩ := three_lift N (c.val:ℤ) (by omega) (by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).1
    dsimp [N]; push_cast; rw [hd,← ieq]; linear_combination he)
  refine ⟨a.val,z,?_⟩
  dsimp [N] at hz; push_cast at hz; linear_combination hz


/-- Every sufficiently large prime congruent to -1 modulo 27 works with the
same sign. Additional conditions on the chosen prime can therefore be imposed. -/
theorem signed_progression (n : ℤ) (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    ∃ s : Bool, ∀ p : ℕ, p.Prime → 5<p → n.natAbs<p → p%27=26 →
      ∀ (q : ℕ) [Fact q.Prime], ∃ X Z : ℤ_[q],
        X^3+(((signed s p:ℤ):ℤ_[q])-X)^3+Z^3=n := by
  obtain ⟨s,h3⟩ := choose_three n hn
  refine ⟨s,fun p pp hp5 small mod => ?_⟩
  have hpmod : (p:ℤ) ≡ -1 [ZMOD 27] := by change (p:ℤ)%27=(-1)%27; omega
  let d := signed s (p:ℤ)
  have dd : d.natAbs=p := by cases s <;> simp [d,signed]
  intro q hq
  change ∃ X Z : ℤ_[q], X^3+((d:ℤ_[q])-X)^3+Z^3=n
  have qp : q.Prime := hq.out
  by_cases hq3 : q=3
  · subst q; exact h3 _ hpmod
  by_cases hq2 : q=2
  · subst q
    have hd : (d:ZMod 2)=1 := by
      have hn0 : (d:ZMod 2)≠0 := by
        intro h
        have hh := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h)
        rw [dd] at hh; have := pp.eq_one_or_self_of_dvd 2 (by simpa using hh); omega
      exact unit_two _ hn0
    obtain ⟨x,z,h,h'⟩ := smooth_two (n:ZMod 2)
    exact lift_fiber n d x z (by rwa [hd]) (by rwa [hd])
  have hq5 : 5≤q := by by_contra! h; interval_cases q <;> norm_num at *
  by_cases e : q=p
  · subst q
    have hdp : (d:ZMod p)=0 := by cases s <;> simp [d,signed]
    by_cases nzero : n=0
    · exact ⟨0,-(d:ℤ_[p]),by rw [nzero]; ring⟩
    have hpn : (n:ZMod p)≠0 := by
      intro hz
      have dv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz)
      have le := Nat.le_of_dvd (Int.natAbs_pos.mpr nzero) (show p∣n.natAbs by simpa using dv)
      omega
    let z := (n:ZMod p)^((2*p-1)/3)
    have root : z^3=(n:ZMod p) := by
      rw [show z^3=(n:ZMod p)^(((2*p-1)/3)*3) by simp [z,pow_mul]]
      rw [show ((2*p-1)/3)*3=(p-1)*2+1 by omega,pow_succ,pow_mul,ZMod.pow_card_sub_one_eq_one hpn]
      ring
    apply lift_fiber n d 0 z
    · simp [hdp,root]
    · exact Or.inl (mul_ne_zero (fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
          ((CharP.cast_eq_zero_iff (ZMod p) p 3).1 h)) (pow_ne_zero _ (by rintro hz; exact hpn (by simpa [hz] using root.symm))))
  have hdq : (d:ZMod q)≠0 := by
    intro hz
    have dv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hz)
    rw [dd] at dv
    exact e ((Nat.prime_dvd_prime_iff_eq qp pp).1 (by simpa using dv))
  obtain ⟨x,z,h,der⟩ := good_reduction hq5 (n:ZMod q) (d:ZMod q) hdq
  exact lift_fiber n d x z h der

/-- Arbitrarily large signed-prime pair sums have integral points on their
fibers over all p-adic integers. -/
theorem signed_primes (n : ℤ) (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (bound : ℕ) :
    ∃ (p : ℕ) (s : Bool), p.Prime ∧ bound<p ∧ ∀ (q : ℕ) [Fact q.Prime],
      ∃ X Z : ℤ_[q], X^3+(((signed s p:ℤ):ℤ_[q])-X)^3+Z^3=n := by
  obtain ⟨s,work⟩ := signed_progression n hn
  obtain ⟨p,hp,pp,mod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max (max bound n.natAbs) 5) (q:=27) (a:=26) (by decide) (by decide)
  exact ⟨p,s,pp,by omega,work p pp (by omega) (by omega) mod⟩

end ThreeCubesResearch.PairSumFibers
