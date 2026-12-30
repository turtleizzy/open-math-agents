import Dec30NXBPell

/-! A kernel calculation selects one of three consecutive Pell iterates. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

set_option maxHeartbeats 8500000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 700000
set_option synthInstance.maxSize 9000

namespace Toric.Binary

abbrev good (u v e x y : ZMod 27) : Prop :=
  3*(e*u*x^2-1)=0 ∧ 3*(e*8*v*y^2-1)=0 ∧ 3*(e*(-25)*x*y-1)=0

abbrev test (u v e : ZMod 27) : Prop := ∀ x y : ZMod 27,
  u*x^2+(-25)*x*y+8*v*y^2=e*12 → good u v e x y ∨
  good u v e ((15871+25*736)*x-16*v*736*y) (2*u*736*x+(15871-25*736)*y) ∨
  good u v e ((503777281+25*23362112)*x-16*v*23362112*y)
    (2*u*23362112*x+(503777281-25*23362112)*y)

theorem table₁ : test 1 5 1 := by decide +kernel
theorem table₂ : test 5 1 (-1) := by decide +kernel

variable {w u v e x y : ℤ}

theorem Pair.align (p : Pair w u v e x y) (h : w%9=4) :
    ∃ f g : ℤ, Pair w u v e f g ∧ good u v e f g := by
  have a : test u v e := by
    rcases p.par with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · push_cast;exact table₁
    push_cast;exact table₂
  have n : (3*w:ℤ) ≡ 12 [ZMOD 27] := by unfold Int.ModEq;norm_num;omega
  have q := (ZMod.intCast_eq_intCast_iff _ _ _).mpr n
  have j := congrArg (Int.cast (R:=ZMod 27)) p.eq
  rw [Int.cast_mul e,q] at j
  unfold value at j
  push_cast at j
  rcases a x y j with m|m|m
  · exact ⟨x,y,p,m⟩
  · exact ⟨_,_,p.act (s:=15871) (t:=736) (by decide) (by decide) (by decide),
      by unfold X Y;push_cast;exact m⟩
  exact ⟨_,_,p.act (s:=503777281) (t:=23362112) (by decide) (by decide) (by decide),
    by unfold X Y;push_cast;exact m⟩

def Aligned (u v e x y : ℤ) := 9∣A u e x-1 ∧ 9∣B v e y-1 ∧ 9∣C e x y-1

theorem residues (h : good u v e x y) : Aligned u v e x y := by
  have l {m : ℤ} (v : ((3*(m-1):ℤ):ZMod 27)=0) : 9∣m-1 := by
    have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp v
    norm_num at a
    omega
  exact ⟨l (by unfold A;push_cast;exact h.1),
    l (by unfold B;push_cast;exact h.2.1),l (by unfold C;push_cast;exact h.2.2)⟩

#print axioms table₁
#print axioms table₂
#print axioms Pair.align
#print axioms residues
end Toric.Binary

end ThreeCubesResearch.NX
