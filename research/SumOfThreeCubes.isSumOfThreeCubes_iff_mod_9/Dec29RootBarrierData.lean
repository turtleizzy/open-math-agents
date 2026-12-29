import Dec29RootBarrierVector

/-! The three candidate scales for a short vector and a nonzero projection. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh Seven Block

structure Scales (D : ℤ) (A : Vec) (E B H K L : ℕ) : Prop where
  hp : 0< H
  kp : 0< K
  lp : 0< L
  le : H≤ K
  eq : B=H*K*L
  coeff : Block.coeff A 0≠0
  first : ((H:ℤ)*K)^2*|Block.coeff A 0| < (B:ℤ)
  second : (2*(E:ℤ)+1)*K*|Block.coeff A 0| *L< (B:ℤ)
  unit : IsCoprime (B:ℤ) (A 0)
  diff : ∀ X : Vec, IsCoprime (B:ℤ) (A 0-D*X 0)
  cop : ∀ r : ℕ, IsCoprime (↑(1+E*r:ℕ):ℤ) (B:ℤ)

def test (D : ℤ) (A : Vec) (E : ℕ) (T : ℕ → Vec) (B g S : ℕ) : Prop :=
  ∃ v, Seven.parallel (g*B) v (T (g*B)) ∧ dot v (D • T (g*B)-A)≠0 ∧
    (S:ℤ)*sz v≤ cost A E*(B:ℤ)

variable {n D : ℤ} {A X : Vec} {T : ℕ → Vec} {E B H K L g S : ℕ}

theorem Scales.bp (s : Scales D A E B H K L) : 0< B := by
  have := s.hp
  have := s.kp
  have := s.lp
  rw [s.eq]; positivity

theorem Scales.cast (s : Scales D A E B H K L) : (B:ℤ)=(H:ℤ)*K*L := by exact_mod_cast s.eq

theorem Scales.at_lift (s : Scales D A E B H K L)
    (f : Fixed n D A E T) {u : ℕ} (hu : 0< u) (du : B∣u)
    (onPlane : polar (A-D • T u) A=0) :
    Contact n D A (T u) B := by
  refine ⟨f.level,onPlane,?_,s.unit,s.diff _,s.coeff⟩
  exact (Int.natCast_dvd_natCast.mpr du).trans
    ((dvd_pow_self _ (by decide : 2≠0)).trans (f.row.precise _ hu))

theorem front (s : Scales D A E B H K L) (f : Fixed n D A E T)
    (ne : polar (A-D • T ((1+E*B)*B)) A≠0) :
    test D A E T B (1+E*B) 1 := by
  let v := (B:ℤ) • Grad A
  have p := s.bp
  have u : ∀ i, (B:ℤ)∣v i-0*(T ((1+E*B)*B) i)^2 := by intro i;simp [v]
  refine ⟨v,f.parallel p (by omega) ⟨B,rfl⟩ (s.cop B) (k:=(B:ℤ))
    (fun i => by simp [v,Grad]) u (fun i => by simp),?_,?_⟩
  · let X := T ((1+E*B)*B)
    change dot v (D • X-A)≠0
    rw [show dot v (D • X-A)= -(B:ℤ)*polar (A-D • X) A by simp [v,Grad,dot,polar];ring]
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) ne
  · rw [Nat.cast_one,one_mul,sc_sz,abs_of_nonneg (by positivity : (0:ℤ)≤ B),mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold cost
    have := sz_nonneg (Grad A)
    omega

#print axioms Scales.at_lift
#print axioms front

end ThreeCubesResearch.RootBarrier
