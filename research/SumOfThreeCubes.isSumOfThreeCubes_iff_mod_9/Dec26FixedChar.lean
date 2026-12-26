import Dec26FixedRing
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.IntervalCases

/-! A single cubic character exactly detects cubes on a fixed ring
when a primitive third root of unity is fixed. -/
namespace ThreeCubesResearch.Fixed
open Dec26GCIntersect

structure Test (R : Type*) [CommRing R] where
  χ : R → ZMod 3
  mul : ∀ a b, a*b ≠ 0 → χ (a*b)=χ a+χ b
  detects : ∀ a, χ a=0 ↔ ∃ z : R, z^3=a

variable {K : Type*} [Field K]

theorem fixed_cube {σ : K ≃+* K} {a : fixed σ} {z : K}
    (hz : z^3=(a:K)) (hf : σ z=z) : ∃ r : fixed σ, r^3=a :=
  ⟨⟨z,IsIntegral.of_pow (by decide : 0<3) (hz.symm ▸ integral a),hf⟩,Subtype.ext hz⟩

private theorem ratio {σ : K ≃+* K} {a : fixed σ} {x y : K}
    (hx : x^3=(a:K)) (hy : y^3=(a:K)) (h0 : y ≠ 0)
    {w : K} (hw : IsPrimitiveRoot w 3) :
    ∃ i < 3, w^i * y=x := by
  have h : (x/y)^3=1 := by
    rw [div_pow,hx,← hy,div_self (pow_ne_zero _ h0)]
  obtain ⟨i,hi,he⟩ := hw.eq_pow_of_pow_eq_one h
  exact ⟨i,hi, (eq_div_iff h0).mp he⟩

theorem root_or_fixed [IsAlgClosed K] (σ : K ≃+* K) (a : fixed σ) :
    (∃ z : fixed σ, z^3=a) ∨ ∃ w : K, IsPrimitiveRoot w 3 ∧ σ w=w := by
  classical
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a:K) (by decide : 0<3)
  by_cases h : σ x=x
  · exact .inl (fixed_cube hx h)
  have hx0 : x ≠ 0 := fun e => h (by rw [e,map_zero])
  let w := σ x/x
  have he : w*x=σ x := div_mul_cancel₀ _ hx0
  have hw : w^3=1 := by
    unfold w
    rw [div_pow,← map_pow,hx,invariant,← hx,div_self (pow_ne_zero _ hx0)]
  have h1 : w ≠ 1 := fun h' => h (by simpa [h'] using he.symm)
  have hp : IsPrimitiveRoot w 3 :=
    isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
      ((Polynomial.mem_nthRootsFinset (by decide : 0 < 3) 1).mpr hw) h1
  by_cases hf : σ w=w
  · exact .inr ⟨w,hp,hf⟩
  have hh : (σ w)^3=1 := by rw [←map_pow,hw,map_one]
  obtain ⟨i,hi,eq⟩ := hp.eq_pow_of_pow_eq_one hh
  have hs : σ w=w^2 := by
    interval_cases i
    · simp only [pow_zero] at eq
      exact False.elim (h1 (σ.injective (eq.symm.trans (map_one σ).symm)))
    · exact False.elim (hf (by simpa using eq.symm))
    · exact eq.symm
  left
  apply fixed_cube (a:=a) (z:=w^2*x)
  · rw [mul_pow,← pow_mul,show 2*3=3*2 by decide,pow_mul,hw,one_pow,one_mul,hx]
  · rw [map_mul,map_pow,hs,← he]
    linear_combination w^2*x*hw

private theorem exponent [IsAlgClosed K] {σ : K ≃+* K} {w : K}
    (hw : IsPrimitiveRoot w 3) (hf : σ w=w) (a : fixed σ) :
    ∃ i : ZMod 3, (a=0 → i=0) ∧ ∀ x : K, x^3=(a:K) → σ x=w^i.val*x := by
  by_cases h0 : a=0
  · subst a
    refine ⟨0,fun _ => rfl,?_⟩
    intro x hx
    have he : x=0 := by simpa using hx
    simp [he]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a:K) (by decide : 0<3)
  have hx0 : x ≠ 0 := fun e => h0 (Subtype.ext (by simp [←hx,e]))
  have hx' : (σ x)^3=(a:K) := by rw [←map_pow,hx,invariant]
  obtain ⟨i,hi,he⟩ := ratio hx' hx hx0 hw
  refine ⟨(i:ZMod 3),fun e => (h0 e).elim,?_⟩
  intro y hy
  obtain ⟨j,_,hj⟩ := ratio hy hx hx0 hw
  rw [← hj,map_mul,map_pow,hf,← he,ZMod.val_natCast,Nat.mod_eq_of_lt hi]
  ring

theorem fixed_test [IsAlgClosed K] {σ : K ≃+* K} {w : K}
    (hw : IsPrimitiveRoot w 3) (hf : σ w=w) : Nonempty (Test (fixed σ)) := by
  choose χ hχ using exponent hw hf
  have inject {i j : ZMod 3} {x : K} (hx : x ≠ 0) (he : w^i.val*x=w^j.val*x) : i=j :=
    ZMod.val_injective 3 (hw.pow_inj (ZMod.val_lt i) (ZMod.val_lt j)
      (mul_right_cancel₀ hx he))
  have nz {a : fixed σ} {x : K} (ha : a ≠ 0) (hx : x^3=(a:K)) : x ≠ 0 :=
    fun e => ha (Subtype.ext (by simp [←hx,e]))
  refine ⟨χ,?_,?_⟩
  · intro a b hab
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a:K) (by decide : 0<3)
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (b:K) (by decide : 0<3)
    have he : (x*y)^3=((a*b:fixed σ):K) := by rw [mul_pow,hx,hy]; rfl
    apply inject (nz hab he)
    rw [←(hχ _).2 _ he, map_mul, (hχ a).2 x hx, (hχ b).2 y hy, ZMod.val_add]
    have hmod (i : ℕ) : w^(i%3) = w^i := by
      rw [hw.eq_orderOf,pow_mod_orderOf]
    rw [hmod,pow_add]
    ring
  · intro a
    constructor
    · intro h
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a:K) (by decide : 0<3)
      exact fixed_cube hx (by simpa [h] using (hχ a).2 x hx)
    · rintro ⟨x,rfl⟩
      by_cases h : x^3=0
      · exact (hχ _).1 h
      have e : (x:K)^3=((x^3:fixed σ):K) := rfl
      apply inject (nz h e)
      rw [←(hχ _).2 _ e,invariant]
      simp

end ThreeCubesResearch.Fixed
