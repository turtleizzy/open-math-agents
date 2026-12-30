import Dec30CBSupplyTower
import Dec30APCorrection
import Dec30CubeDetectDifference

/-! Splitting of degree-one primes and an obstruction to a cubic root by good reduction. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Supply

open NumberField CubeDetect
open scoped Classical

set_option maxHeartbeats 2500000

section Lower

variable {K : Type} [Field K] [NumberField K] {L p : ℕ} {u v m : ℤ}
variable [hp : Fact p.Prime] {S : Type} [Field S] [CharP S p]

theorem linear_root (t : IC →+* S) (f g : K →ₐ[ℚ] ℂ)
    (a : CubeDetect.over p (t.comp (integralMap f))=CubeDetect.over p (t.comp (integralMap g)))
    {x b : 𝓞 K} (e : x^3=u+v*b) (d : b^2=6) (h : f b=g b)
    (l : 6∣p-1) (n : 6<p) (r : ZMod p) (i : r^2=6)
    (z : ∀ s : ZMod p, s^2=6 → (u:ZMod p)+v*s≠0 ∧ hit u v s) :
    f x=g x := by
  have b6 : ((6:ℤ):ZMod p)≠0 := by
    push_cast
    rw [show (6:ZMod p)=((6:ℕ):ZMod p) by norm_num,Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) n
  have b2 : t (integralMap f b)^2=((6:ℤ):S) := by
    rw [←map_pow,←map_pow,d,map_ofNat,map_ofNat];norm_num
  obtain ⟨-,k,y⟩ := all_roots (p:=p) (dvd_trans (show 2∣6 by decide) l)
    b2 b6 ⟨r,by simpa⟩
  have k2 : (k:ZMod p)^2=6 := by
    let w : ZMod p →+* S := ZMod.castHom (dvd_refl p) S
    apply w.injective
    rw [map_pow,map_natCast,map_ofNat,y,b2];norm_num
  obtain ⟨u0,q⟩ := z _ k2
  have b3 : t (integralMap f x)^3=((u+v*k:ℤ):S) := by
    rw [←map_pow,←map_pow,e,map_add,map_mul,map_intCast,map_intCast,
      map_add,map_mul,map_intCast,map_intCast,←y]
    push_cast
    rfl
  obtain ⟨w,k',t'⟩ := all_roots (p:=p) (dvd_trans (show 3∣6 by decide) l)
    b3 (by simpa using u0) (by simpa [hit] using q)
  have j := agrees _ _ a (x:=x) t'
  have a3 : (3:S)≠0 := by
    rw [show (3:S)=((3:ℕ):S) by norm_num,Ne,CharP.cast_eq_zero_iff S p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have b' : integralMap f b=integralMap g b := Subtype.ext h
  have v : integralMap f x ^ 3=integralMap g x ^ 3 := by
    rw [←map_pow,←map_pow,e,map_add,map_mul,map_intCast,map_intCast,
      map_add,map_mul,map_intCast,map_intCast,b']
  have q := separate t (show ((3:ℕ):S)≠0 by simpa using a3) v w j
  exact congrArg (fun e : IC => (e:ℂ)) q

theorem Atlas.lower (A : Atlas K L u v) (h : Test L u v p)
    (a : 6∣L) (b : 6<p) (n : u^2-6*v^2=m^3) (v0 : (m:ZMod p)≠0) :
    Module.finrank ℚ K ≤ Nat.card (Above K p) := by
  obtain ⟨S,f,c,⟨t⟩⟩ := CubeDetect.common p
  obtain ⟨-,j,r,e,x,y⟩ := h
  let P := fun i : K →ₐ[ℚ] ℂ => CubeDetect.over p (t.comp (integralMap i))
  have i := a.trans j
  have z : ((-2:ℤ):ZMod p)≠0 := by
    push_cast
    rw [neg_ne_zero,show (2:ZMod p)=((2:ℕ):ZMod p) by norm_num,Ne,
      CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have k : Function.Injective P := by
    intro l g q
    have h6 : ((6:ℤ):ZMod p)≠0 := by
      push_cast
      rw [show (6:ZMod p)=((6:ℕ):ZMod p) by norm_num,Ne,CharP.cast_eq_zero_iff (ZMod p) p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) b
    have w := distinguish t l g q (dvd_trans (show 2∣6 by decide) i)
      (x:=A.b) (m:=6) (by simpa using A.pb) h6 ⟨r,by simpa⟩
    refine A.ext _ _ ?_ w ?_ ?_
    · exact distinguish t l g q j (x:=A.a) (m:=1) (by simpa using A.pa.pow_eq_one)
        (by simp) ⟨1,by simp⟩
    · exact linear_root t l g q (x:=A.c) (u:=4) (v:=2)
        (by simpa using A.pc) A.pb w i b r e (fun _ v => paint e x (by decide) z v)
    exact linear_root t l g q A.pd A.pb w i b r e (fun _ t => paint e y n v0 t)
  let : Finite (Above K p) :=
    (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) (Ideal.span {(p:ℤ)})).to_subtype
  simpa only [Nat.card_eq_fintype_card,AlgHom.card] using Nat.card_le_card_of_injective P k

#print axioms linear_root
#print axioms Atlas.lower

end Lower

section Total

open Ideal Finset
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {L p : ℕ} {u v m : ℤ}
variable [hp : Fact p.Prime]

theorem Atlas.total (c : Atlas K L u v) (g0 : Test L u v p)
    (i : 6∣L) (a0 : 6<p) (g : u^2-6*v^2=m^3) (n : (m:ZMod p)≠0) :
    Nat.card (Above K p)=Module.finrank ℚ K ∧
      ∀ P : Above K p, P.val.absNorm=p := by
  let J := Ideal.span {(p:ℤ)}
  let : Fintype (Above K p) :=
    (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) J).fintype
  let f (P : Above K p) := P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ
  have a (P : Above K p) : 1≤ f P := by
    let : P.val.IsPrime := P.property.1
    exact Nat.mul_pos (ramificationIdx_pos ..) (inertiaDeg_pos ..)
  have b : ∑ P : Above K p, f P=Module.finrank ℚ K :=
    (Ideal.sum_ramification_inertia_eq_finrank J (𝓞 K)).trans (RingOfIntegers.rank K)
  have d : (∑ _P : Above K p, 1 : ℕ)=Nat.card (Above K p) := by simp [Nat.card_eq_fintype_card]
  have l := c.lower g0 i a0 g n
  have e : Nat.card (Above K p)=Module.finrank ℚ K := by
    refine le_antisymm ?_ l
    rw [←b,←d]
    exact sum_le_sum fun P _ => a P
  refine ⟨e,?_⟩
  intro P
  have t : f P≤1 := by
    by_contra! t
    have w := sum_lt_sum (fun q _ => a q) ⟨P,mem_univ _,t⟩
    rw [d,b,e] at w
    exact lt_irrefl _ w
  let : P.val.IsPrime := P.property.1
  let : P.val.LiesOver J := P.property.2
  have y := le_trans (Nat.le_mul_of_pos_left _ (ramificationIdx_pos P.val ℤ)) t
  have u := le_antisymm y (inertiaDeg_pos P.val ℤ)
  have w := Ideal.pow_inertiaDeg p P.val
  rw [u,pow_one] at w
  exact w.symm


theorem Atlas.pass (A : Atlas K L u v) (P : Ideal (𝓞 K)) [P.IsMaximal] (h : P.absNorm=p)
    (l : 0<L) (q : L<p) : Test L u v p := by
  obtain ⟨t⟩ := prime_image P h
  have vl : (L:ZMod p)≠0 := by
    rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.not_dvd_of_pos_of_lt l q
  have b := primitive_image t vl A.pa
  refine ⟨hp.out,(b.pow_eq_one_iff_dvd _).mp
    (ZMod.pow_card_sub_one_eq_one (b.ne_zero l.ne')),t A.b,?_,⟨t A.c,?_⟩,⟨t A.d,?_⟩⟩
  · rw [←map_pow,A.pb,map_ofNat]
  · rw [←map_pow,A.pc,map_add,map_mul,map_ofNat,map_ofNat];norm_num
  rw [←map_pow,A.pd,map_add,map_mul,map_intCast,map_intCast]

#print axioms Atlas.total
#print axioms Atlas.pass

end Total

section Fiber

open Ideal Finset
open scoped nonZeroDivisors
open Filter Topology

variable {K : Type} [Field K] [NumberField K] {L p : ℕ} {u v m : ℤ}

theorem Atlas.fiber (c : Atlas K L u v) (l : 0<L) (i : 6∣L) (q : L<p) (z : 6<p)
    (g : u^2-6*v^2=m^3) (n : (m:ZMod p)≠0) :
    Nat.card (Fiber K p)=if Test L u v p then Module.finrank ℚ K else 0 := by
  split
  next h =>
    let : Fact p.Prime := ⟨h.1⟩
    obtain ⟨z,w⟩ := c.total h i z g n
    let get (P : Fiber K p) : Above K p :=
      ⟨P.val.val.val.val,P.val.val.property.isPrime,by
        apply (Ideal.liesOver_span_iff P.val.val.property.ne_top (Nat.prime_iff_prime_int.mp h.1)).mpr
        have y : (p:𝓞 K) ∈ P.val.val.val.val := by
          have r := P.val.val.val.val.absNorm_mem
          rw [show P.val.val.val.val.absNorm=p from P.property] at r
          exact r
        simpa using y⟩
    have non (P : Above K p) : P.val≠⊥ :=
      fun e => h.1.ne_zero ((w P).symm.trans (absNorm_eq_zero_iff.mpr e))
    let put (P : Above K p) : Fiber K p :=
      ⟨⟨⟨⟨P.val,mem_nonZeroDivisors_of_ne_zero (non P)⟩,P.property.1.isMaximal (non P)⟩,
        show (P.val.absNorm).Prime by rw [w];exact h.1⟩,w P⟩
    exact (Nat.card_congr (show Fiber K p ≃ Above K p from
      ⟨get,put,fun _ => rfl,fun _ => rfl⟩)).trans z
  next h =>
    have : IsEmpty (Fiber K p) := by
      refine ⟨fun P => ?_⟩
      let : Fact p.Prime := ⟨P.property ▸ P.val.property⟩
      let : P.val.val.val.val.IsMaximal := P.val.val.property
      exact h (c.pass _ (show P.val.val.val.val.absNorm=p from P.property) l q)
    simp


theorem Atlas.rate (c : Atlas K L u v) (l : 0<L) (i : 6∣L)
    (g : u^2-6*v^2=m^3) (n : m≠0) :
    Rate (Test L u v) (1/(Module.finrank ℚ K:ℝ)) := by
  have z : 0<Module.finrank ℚ K := Module.finrank_pos
  apply rate_count (mass_limit K) (by exact_mod_cast z.ne')
  filter_upwards [eventually_gt_atTop L,eventually_gt_atTop m.natAbs,
    eventually_gt_atTop 6] with p hp h q
  have a : (m:ZMod p)≠0 := by
    rw [Ne,CharP.intCast_eq_zero_iff (ZMod p) p]
    intro d
    have w := Int.natAbs_dvd_natAbs.mpr d
    simp only [Int.natAbs_natCast] at w
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr n) h w
  rw [mass,c.fiber l i hp q g a]
  by_cases t : Test L u v p <;> simp [flag,t]

#print axioms Atlas.fiber
#print axioms Atlas.rate

end Fiber

section Witness

open Ideal

variable {K : Type} [Field K] [NumberField K] {L p k : ℕ} {u v : ℤ}

theorem Atlas.noncube (A : Atlas K L 1 0) (i : 6∣L) (b₀ : Test L 1 0 p) (h : 6<p)
    [hp : Fact p.Prime] {r : ZMod p} (b : r^2=6)
    (o : ((u^2-6*v^2:ℤ):ZMod p)≠0) (d : ¬hit (first u v) (second u v) r) :
    ∀ x : K, x^3≠first u v+second u v*(A.b:K) := by
  obtain ⟨w,g⟩ := A.total b₀ i h (show (1:ℤ)^2-6*0^2=1^3 by decide)
    (by simp)
  obtain ⟨P⟩ : Nonempty (Above K p) := (Nat.card_pos_iff.mp
    (w.symm ▸ Module.finrank_pos : 0<Nat.card (Above K p))).1
  have hn : P.val≠⊥ := fun f => hp.out.ne_zero ((g P).symm.trans (absNorm_eq_zero_iff.mpr f))
  have : P.val.IsMaximal := P.property.1.isMaximal hn
  obtain ⟨t⟩ := prime_image P.val (g P)
  intro x e
  let m := algebraMap (𝓞 K) K
  let y := (first u v : 𝓞 K)+second u v*A.b
  have z : x^3=m y := by unfold y;rw [map_add,map_mul,map_intCast,map_intCast,e]
  have n : IsIntegral ℤ x :=
    IsIntegral.of_pow (R:=ℤ) (by decide : 0<3) (z.symm ▸ (show IsIntegral ℤ (m y) from y.property))
  let X : 𝓞 K := ⟨x,n⟩
  have E : X^3=y := by
    apply (show Function.Injective m from RingOfIntegers.coe_injective)
    rw [map_pow]
    exact z
  have w : hit (first u v) (second u v) (t A.b) := by
    refine ⟨t X,?_⟩
    rw [←map_pow,E]
    unfold y
    rw [map_add,map_mul,map_intCast,map_intCast]
  have s : t A.b^2=6 := by rw [←map_pow,A.pb,map_ofNat]
  exact d (paint s w (norm u v) o b).2

#print axioms Atlas.noncube

end Witness

end ThreeCubesResearch.Bridge.Supply
end
