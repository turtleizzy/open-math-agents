import Dec30CubeDetectCorrection
import Dec30CBTuneGrid

/-! A cyclotomic field with one quadratic and two cubic radicals, including a sign-ratio test. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Supply

open NumberField CubeDetect
open scoped Classical

set_option maxHeartbeats 2500000

section Base

/-- Linear values at a square root of six. -/
def hit (u v : ℤ) {p : ℕ} (r : ZMod p) := ∃ z : ZMod p, z^3=u+v*r

def Test (L : ℕ) (u v : ℤ) (p : ℕ) :=
  Nat.Prime p ∧ L∣p-1 ∧ ∃ r : ZMod p, r^2=6 ∧ hit 4 2 r ∧ hit u v r

structure Atlas (K : Type) [Field K] [NumberField K] (L : ℕ) (u v : ℤ) where
  a : 𝓞 K
  b : 𝓞 K
  c : 𝓞 K
  d : 𝓞 K
  pa : IsPrimitiveRoot a L
  pb : b^2=6
  pc : c^3=4+2*b
  pd : d^3=u+v*b
  ext : ∀ f g : K →ₐ[ℚ] ℂ, f a=g a → f b=g b → f c=g c → f d=g d → f=g

variable {K : Type} [Field K] [NumberField K] {L p : ℕ} {u v : ℤ}

theorem atlas_of {a b c d : K} (pa : IsPrimitiveRoot a L) (lp : 0<L)
    (pb : b^2=6) (pc : c^3=4+2*b) (pd : d^3=u+v*b)
    (gen : ∀ f g : K →ₐ[ℚ] ℂ, f a=g a → f b=g b → f c=g c → f d=g d → f=g) :
    Nonempty (Atlas K L u v) := by
  have ai (z : ℤ) : IsIntegral ℤ (z:K) :=
    by simpa using (isIntegral_algebraMap (R:=ℤ) (A:=K) (x:=z))
  have bi : IsIntegral ℤ b := IsIntegral.of_pow (R:=ℤ) (by decide : 0<2)
    (pb.symm ▸ (show IsIntegral ℤ (6:K) by simpa using ai 6))
  have ci : IsIntegral ℤ c := IsIntegral.of_pow (R:=ℤ) (by decide : 0<3)
    (pc.symm ▸ (show IsIntegral ℤ (4:K) by simpa using ai 4).add
      ((show IsIntegral ℤ (2:K) by simpa using ai 2).mul bi))
  have di : IsIntegral ℤ d := IsIntegral.of_pow (R:=ℤ) (by decide : 0<3)
    (pd.symm ▸ (ai u).add ((ai v).mul bi))
  let A : 𝓞 K := ⟨a,pa.isIntegral lp⟩
  let B : 𝓞 K := ⟨b,bi⟩
  let C : 𝓞 K := ⟨c,ci⟩
  let D : 𝓞 K := ⟨d,di⟩
  have i : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  refine ⟨⟨A,B,C,D,IsPrimitiveRoot.of_map_of_injective
    (show IsPrimitiveRoot (algebraMap (𝓞 K) K A) L from pa) i,?_,?_,?_,gen⟩⟩
  · apply i
    rw [map_pow,map_ofNat]
    exact pb
  · apply i
    rw [map_pow,map_add,map_mul,map_ofNat,map_ofNat]
    exact pc
  apply i
  rw [map_pow,map_add,map_mul,map_intCast,map_intCast]
  exact pd

theorem rad {d : ℕ} (e : d.Prime) (m : K) :
    ∃ (F : Type) (_f : Field F) (_n : @NumberField F _f)
      (j : K →ₐ[ℚ] F) (a : F), a^d=j m ∧
      (∀ i h : F →ₐ[ℚ] ℂ, i.comp j=h.comp j → i a=h a → i=h) ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ K*d ∧
      ((∀ x : K, x^d≠m) → Module.finrank ℚ F=Module.finrank ℚ K*d) := by
  by_cases h : ∃ x : K, x^d=m
  · obtain ⟨x,b⟩ := h
    exact ⟨K,inferInstance,inferInstance,AlgHom.id ℚ K,x,b,
      fun _ _ g _ => by simpa using g,Nat.le_mul_of_pos_right _ e.pos,
      fun r => (r x b).elim⟩
  push Not at h
  let f := Polynomial.X^d-Polynomial.C m
  have ir : Irreducible f := X_pow_sub_C_irreducible_of_prime e h
  let : Fact (Irreducible f) := ⟨ir⟩
  let F := AdjoinRoot f
  let : FiniteDimensional K F := (AdjoinRoot.powerBasis ir.ne_zero).finite
  let : NumberField F := NumberField.of_module_finite K F
  let j := AdjoinRoot.ofAlgHom ℚ f
  have n : Module.finrank ℚ F=Module.finrank ℚ K*d := by
    rw [←Module.finrank_mul_finrank ℚ K F,(AdjoinRoot.powerBasis ir.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
    simp [f]
  refine ⟨F,inferInstance,inferInstance,j,AdjoinRoot.root f,?_,
    fun i h a b => AdjoinRoot.algHom_ext' a b,n.le,fun _ => n⟩
  have t : Polynomial.aeval (AdjoinRoot.root f) f=0 :=
    (AdjoinRoot.aeval_eq f).trans (AdjoinRoot.mk_eq_zero.mpr (dvd_refl _))
  change AdjoinRoot.root f ^ d=AdjoinRoot.of f m
  simpa [f,sub_eq_zero] using t

#print axioms atlas_of
#print axioms rad

end Base

section Build

variable {K : Type} [Field K] [NumberField K] {L : ℕ} {u v : ℤ}

theorem principal (L : ℕ) [NeZero L] :
    ∃ (K : Type) (_f : Field K) (_k : @NumberField K _f),
      Nonempty (Atlas K L 1 0) ∧ Module.finrank ℚ K≤L.totient*2*3 := by
  let F := CyclotomicField L ℚ
  let : IsCyclotomicExtension {L} ℚ F := CyclotomicField.isCyclotomicExtension L ℚ
  have h := IsCyclotomicExtension.zeta_spec L ℚ F
  obtain ⟨E,i,j,l,B,b,ee,be,-⟩ := rad (K:=F) Nat.prime_two 6
  obtain ⟨G,t,z,m,C,c,eg,bg,-⟩ := rad (K:=E) Nat.prime_three (4+2*B)
  have n : Module.finrank ℚ F=L.totient := IsCyclotomicExtension.Rat.finrank L F
  rw [n] at be
  refine ⟨G,t,z,atlas_of ((h.map_of_injective l.injective).map_of_injective m.injective)
    (NeZero.pos L) (b:=m B) (c:=C) (d:=1) ?_ ?_ (by simp) ?_,
    bg.trans (Nat.mul_le_mul_right _ be)⟩
  · rw [←map_pow,b,map_ofNat,map_ofNat]
  · rw [c,map_add,map_mul,map_ofNat,map_ofNat]
  intro f g a b c _
  apply eg _ _ _ c
  apply ee _ _ _ b
  apply (h.powerBasis ℚ).algHom_ext
  rw [h.powerBasis_gen ℚ]
  exact a

theorem extend (A : Atlas K L 1 0) (l : 0<L) (i : 3∣L)
    (nc : ∀ x : K, x^3≠u+v*(A.b:K)) :
    ∃ (F : Type) (_f : Field F) (_n : @NumberField F _f),
      Nonempty (Atlas F L u v) ∧ Module.finrank ℚ F=Module.finrank ℚ K*3 := by
  obtain ⟨F,j,h,m,d,e,g,-,n⟩ := rad (K:=K) Nat.prime_three (u+v*(A.b:K))
  let y := algebraMap (𝓞 K) K
  have ai : Function.Injective y := RingOfIntegers.coe_injective
  have b : (A.b:K)^2=6 := by
    have h := congrArg y A.pb
    rw [map_pow,map_ofNat] at h
    exact h
  have c : (A.c:K)^3=4+2*(A.b:K) := by
    have h := congrArg y A.pc
    rw [map_pow,map_add,map_mul,map_ofNat,map_ofNat] at h
    exact h
  refine ⟨F,j,h,atlas_of ((A.pa.map_of_injective ai).map_of_injective m.injective) l
    (b:=m A.b) (c:=m A.c) (d:=d) ?_ ?_ ?_ ?_,n nc⟩
  · rw [←map_pow,b,map_ofNat]
  · rw [←map_pow,c,map_add,map_mul,map_ofNat,map_ofNat]
  · rw [e,map_add,map_mul,map_intCast,map_intCast]
  intro f z a b c d
  apply g _ _ _ d
  refine A.ext _ _ a b c ?_
  have d3 : A.d^3=1 := by simpa using A.pd
  have dL : A.d^L=1 := by obtain ⟨t,rfl⟩ := i;rw [pow_mul,d3,one_pow]
  have : NeZero L := ⟨l.ne'⟩
  obtain ⟨t,-,r⟩ := A.pa.eq_pow_of_pow_eq_one dL
  rw [←r]
  change f (m (y (A.a^t)))=z (m (y (A.a^t)))
  simp only [map_pow]
  exact congrArg (fun x => x^t) a

#print axioms principal
#print axioms extend

end Build

section Finite

variable {p k : ℕ} [Fact p.Prime] {r s : ZMod p} {u v m : ℤ}

theorem paint (e : r^2=6) (i : hit u v r) (n : u^2-6*v^2=m^3)
    (v0 : (m:ZMod p)≠0) (f : s^2=6) :
    (u:ZMod p)+v*s≠0 ∧ hit u v s := by
  have g := congrArg (Int.cast (R:=ZMod p)) n
  push_cast at g
  have a : ((u:ZMod p)+v*r)*(u-v*r)=m^3 := by
    linear_combination g-(v:ZMod p)^2*e
  have b : ((u:ZMod p)+v*r)*(u-v*r)≠0 := a.trans_ne (pow_ne_zero 3 v0)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (f.trans e.symm) with h|h
  · rw [h];exact ⟨left_ne_zero_of_mul b,i⟩
  unfold hit
  rw [h,mul_neg,←sub_eq_add_neg]
  obtain ⟨z,t⟩ := i
  refine ⟨right_ne_zero_of_mul b,m/z,?_⟩
  rw [div_pow,t,←a,mul_comm _ (u-v*r),mul_div_cancel_right₀ _ (left_ne_zero_of_mul b)]

def first (u v : ℤ) := (u^2-6*v^2)*u
def second (u v : ℤ) := -(u^2-6*v^2)*v

theorem norm (u v : ℤ) :
    first u v^2-6*second u v^2=(u^2-6*v^2)^3 := by unfold first second;ring

theorem value (h : r^2=6) (u v : ℤ) :
    ((first u v:ℤ):ZMod p)+second u v*r=(u+v*r)*(u-v*r)^2 := by
  unfold first second
  push_cast
  linear_combination ((v:ZMod p)^2*(u-v*r))*h

theorem fail (a : p=3*k+1) (e : r^2=6) (g : hit (first u v) (second u v) r)
    (b : (u:ZMod p)+v*r≠0) (q : (u:ZMod p)-v*r≠0) : ((u:ZMod p)+r*v)^k=((u:ZMod p)-r*v)^k := by
  obtain ⟨z,t⟩ := g
  rw [value e] at t
  have i : ((u:ZMod p)+v*r)=((z/((u:ZMod p)-v*r))^3)*((u:ZMod p)-v*r) := by
    rw [div_pow,t]
    field_simp
  have j : ((u:ZMod p)+v*r)^k=((u:ZMod p)-v*r)^k := by
    by_cases h : z=0
    · rw [h,zero_pow (by decide)] at t
      exact (mul_ne_zero b (pow_ne_zero 2 q) t.symm).elim
    rw [i,mul_pow,←pow_mul,show 3*k=p-1 by omega,
      ZMod.pow_card_sub_one_eq_one (div_ne_zero h q),one_mul]
  simpa [mul_comm] using j

theorem same (a : p=3*k+1) (e : r^2=6)
    (g : ((u:ZMod p)+r*v)^k=((u:ZMod p)-r*v)^k)
    (q : (u:ZMod p)-v*r≠0) : hit (first u v) (second u v) r := by
  apply Tune.Choice.cube a
  rw [value e,mul_pow,show ((u:ZMod p)+v*r)^k=((u:ZMod p)-v*r)^k by
    simpa [mul_comm] using g,←pow_mul,←pow_add,show k+2*k=p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one q

theorem both (e : r^2=6) (h : ((u^2-6*v^2:ℤ):ZMod p)≠0) :
    (u:ZMod p)+v*r≠0 ∧ (u:ZMod p)-v*r≠0 := by
  have j : ((u:ZMod p)+v*r)*(u-v*r)=((u^2-6*v^2:ℤ):ZMod p) := by
    push_cast
    linear_combination -(v:ZMod p)^2*e
  exact ⟨left_ne_zero_of_mul (j.trans_ne h),right_ne_zero_of_mul (j.trans_ne h)⟩

#print axioms paint
#print axioms fail
#print axioms same

end Finite

end ThreeCubesResearch.Bridge.Supply
end
