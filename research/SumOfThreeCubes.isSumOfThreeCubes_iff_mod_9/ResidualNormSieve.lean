import ResidualNormClasses
import PureCubic425Bound

/-! Congruence tests on each integral Eisenstein factor class of a primitive
binary residual. The same factor must work at every tested prime. -/

namespace ThreeCubesResearch.ResidualNormSieve
open QuadraticAlgebra EisensteinResidual EisensteinCube ResidualNormClasses

private def first (q : ℕ) (j k : ℤ) (r s : ZMod q) :=
  (j:ZMod q)*(r^3+s^3-3*r*s^2)-k*(3*r*s*(r-s))

private def second (q : ℕ) (j k : ℤ) (r s : ZMod q) :=
  (j:ZMod q)*(3*r*s*(r-s))+k*(r^3+s^3-3*r*s^2)-k*(3*r*s*(r-s))

private def direction (m : ℕ) (j k : ℤ) (q : ℕ) [NeZero q] (unit : Bool) (r s : ZMod q) : Prop :=
  let A := first q j k r s
  let B := second q j k r s
  (A≠0 ∨ B≠0) ∧ ∃ v : ZMod q, (unit=true → v≠0) ∧ A^3+B^3=(m:ZMod q)*v^3

private instance (m : ℕ) (j k : ℤ) (q : ℕ) [NeZero q] (unit : Bool) (r s : ZMod q) :
    Decidable (direction m j k q unit r s) := by unfold direction;infer_instance

def Local (m : ℕ) (j k : ℤ) (q : ℕ) [NeZero q] (unit : Bool) : Prop :=
  ∃ r s : ZMod q, direction m j k q unit r s

private def Projective (m : ℕ) (j k : ℤ) (q : ℕ) [NeZero q] (unit : Bool) : Prop :=
  direction m j k q unit 1 0 ∨ ∃ r : ZMod q, direction m j k q unit r 1

private instance (m : ℕ) (j k : ℤ) (q : ℕ) [NeZero q] (unit : Bool) :
    Decidable (Projective m j k q unit) := by unfold Projective;infer_instance

private theorem projective_of {m q : ℕ} [Fact q.Prime] {j k : ℤ} {unit : Bool}
    (h : Local m j k q unit) : Projective m j k q unit := by
  obtain ⟨r,s,h⟩ := h
  obtain ⟨ab,v,hv,eq⟩ := h
  have scale (c : ZMod q) (hc : c≠0) : direction m j k q unit (c*r) (c*s) := by
    have ha : first q j k (c*r) (c*s)=c^3*first q j k r s := by unfold first;ring
    have hb : second q j k (c*r) (c*s)=c^3*second q j k r s := by unfold second;ring
    change (_ ∨ _) ∧ ∃ _, _ ∧ _
    rw [ha,hb]
    refine ⟨ab.imp (mul_ne_zero (pow_ne_zero 3 hc)) (mul_ne_zero (pow_ne_zero 3 hc)),
      c^3*v,fun U => mul_ne_zero (pow_ne_zero 3 hc) (hv U),?_⟩
    linear_combination c^9*eq
  by_cases zero : s=0
  · subst s
    have hr : r≠0 := by rintro rfl;simp [first,second] at ab
    exact Or.inl (by simpa [hr] using scale r⁻¹ (inv_ne_zero hr))
  · exact Or.inr ⟨s⁻¹*r,by simpa [zero] using scale s⁻¹ (inv_ne_zero zero)⟩

private theorem local_of {m : ℕ} {j k r s a b v : ℤ}
    (cop : IsCoprime a b) (eq : a^3+b^3=(m:ℤ)*v^3)
    (ha : a=j*realCube r s-k*imagCube r s)
    (hb : b=j*imagCube r s+k*realCube r s-k*imagCube r s)
    (q : ℕ) [NeZero q] (hq : 1<q) (unit : Bool) (hv : unit=true → (v:ZMod q)≠0) :
    Local m j k q unit := by
  let : Fact (1<q) := ⟨hq⟩
  refine ⟨r,s,?_⟩
  change (_ ∨ _) ∧ ∃ _, _ ∧ _
  dsimp only [first,second]
  have A := congrArg (fun t:ℤ=>(t:ZMod q)) ha
  have B := congrArg (fun t:ℤ=>(t:ZMod q)) hb
  simp only [realCube,imagCube,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat] at A B
  rw [←A,←B]
  refine ⟨?_,v,hv,?_⟩
  · by_contra! zero
    obtain ⟨i,j,h⟩ := cop
    have I := congrArg (fun t:ℤ=>(t:ZMod q)) h
    simp [zero.1,zero.2] at I
  · exact_mod_cast congrArg (fun t:ℤ=>(t:ZMod q)) eq

def pass (m : ℕ) (j k : ℤ) : Bool :=
  decide (Projective m j k 2 true) && decide (Projective m j k 7 true) &&
  decide (Projective m j k 13 true) && decide (Projective m j k 29 false)

private theorem parity_of_local {m : ℕ} {j k : ℤ} (E : Local m j k 2 true) :
    (m:ℤ)≡j+k [ZMOD 2] := by
  obtain ⟨r,s,hp,v,vnz,eq⟩ := E
  have tbl : ∀ j k r s v m : ZMod 2,
      let R := r^3+s^3-3*r*s^2
      let S := 3*r*s*(r-s)
      let a := j*R-k*S
      let b := j*S+k*R-k*S
      (a≠0 ∨ b≠0) → v≠0 → a^3+b^3=m*v^3 → m=j+k := by decide +kernel
  apply (ZMod.intCast_eq_intCast_iff (m:ℤ) (j+k) 2).mp
  simpa using tbl (j:ZMod 2) (k:ZMod 2) r s v (m:ZMod 2) hp (vnz rfl) eq

theorem at_two {m : ℕ} {j k : ℤ} (h : pass m j k=true) : (m:ℤ)≡j+k [ZMOD 2] := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at h
  apply parity_of_local
  rcases h.1.1.1 with H|⟨r,H⟩
  · exact ⟨1,0,H⟩
  · exact ⟨r,1,H⟩

theorem class_parity {m : ℕ} {v : ℤ} (odd : (v:ZMod 2)≠0) (d t : Eis)
    (cop : IsCoprime (d*t^3).re (d*t^3).im)
    (eq : (d*t^3).re^3+(d*t^3).im^3=(m:ℤ)*v^3) : (m:ℤ)≡d.re+d.im [ZMOD 2] :=
  parity_of_local (local_of cop eq (coordinates d t).1 (coordinates d t).2 2 (by decide) true (fun _ => odd))

private theorem scale_units {m : ℕ} {z u : ℤ} (eq : z^3+(m:ℤ)*u^3=114) :
    (u:ZMod 2)≠0 ∧ (u:ZMod 7)≠0 ∧ (u:ZMod 13)≠0 := by
  let down := ZMod.castHom (show 2∣8 by decide) (ZMod 2)
  have two : ∀ m u z : ZMod 8, z^3+m*u^3=114 → down u≠0 := by decide +kernel
  have red (q : ℕ) : (z:ZMod q)^3+(m:ZMod q)*(u:ZMod q)^3=114 := by
    exact_mod_cast congrArg (fun t:ℤ=>(t:ZMod q)) eq
  refine ⟨by simpa [down] using two _ _ _ (red 8),?_,?_⟩
  · intro h
    have E := red 7
    simp [h] at E
    exact (by decide +kernel : ∀ t : ZMod 7, t^3≠114) _ E
  · intro h
    have E := red 13
    simp [h] at E
    exact (by decide +kernel : ∀ t : ZMod 13, t^3≠114) _ E

theorem necessary {m : ℕ} {x y z u : ℤ} (free : CubeFreeResidual.CubeFree m)
    (rep : x^3+y^3+z^3=114) (residual : z^3+(m:ℤ)*u^3=114) :
    ∃ d : Eis, 0<d.norm ∧ d.norm∣(m:ℤ) ∧ IsCoprime d.re d.im ∧
      d.re%3=1 ∧ d.im%3=1 ∧ pass m d.re d.im=true := by
  obtain ⟨g,v,d,t,_,_,gu,cop,eq,pos,dv,dc,j3,k3⟩ := ramified (Or.inr (by decide)) free rep residual
  obtain ⟨A,B⟩ := coordinates d t
  have units := scale_units residual
  have nv (q : ℕ) (hu : (u:ZMod q)≠0) : (v:ZMod q)≠0 := by
    intro zero
    exact hu (by simp [gu,zero])
  refine ⟨d,pos,dv,dc,j3,k3,?_⟩
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq]
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact projective_of (local_of cop eq A B 2 (by decide) true (fun _ => nv 2 units.1))
  · exact projective_of (local_of cop eq A B 7 (by decide) true (fun _ => nv 7 units.2.1))
  · exact projective_of (local_of cop eq A B 13 (by decide) true (fun _ => nv 13 units.2.2))
  · exact projective_of (local_of cop eq A B 29 (by decide) false (by simp))

end ThreeCubesResearch.ResidualNormSieve
