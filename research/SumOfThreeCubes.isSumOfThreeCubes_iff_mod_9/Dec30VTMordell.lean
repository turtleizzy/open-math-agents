import Dec30VTRootUnit

/-! The integral points of x²=2y³+3 and a quadratic polynomial which cannot be a cube. -/
namespace ThreeCubesResearch.VT.RootThree

set_option maxHeartbeats 1800000

variable {x y w : ℤ}

theorem mordell (h : x^2=2*y^3+3) : y= -1 ∧ (x=1 ∨ x= -1) := by
  let q := -y
  have e : x^2=3-2*q^3 := by unfold q;linear_combination h
  have z : ∀ i j : ZMod 9, i^2=3-2*j^3 → 3*j=3 := by decide +kernel
  have d : 3*q≡3 [ZMOD 9] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    apply z
    simpa using congrArg (Int.cast (R:=ZMod 9)) e
  change 3*q%9=3 at d
  have l : q%3=1 := by omega
  have g : q≤1 := by
    by_contra! i
    have j := (show Odd 3 by decide).strictMono_pow (R:=ℤ) i
    norm_num at j
    nlinarith [sq_nonneg x]
  have k : q=1 := by
    by_contra n
    have t : 2∣x-1 := by
      by_contra a
      obtain ⟨u,i⟩ : 2∣x := by omega
      rw [i] at e
      ring_nf at e
      omega
    obtain ⟨b,u⟩ := t
    apply obstruction (by omega : q≤ -2) l (b:=b)
    rw [show x=1+2*b by omega] at e
    linarith
  rw [k] at e
  have b : (x-1)*(x+1)=0 := by linarith
  unfold q at k
  rcases mul_eq_zero.mp b with i|i <;> omega

theorem quadratic (h : 1-4*w-8*w^2=y^3) : w=0 := by
  have p := mordell (x:=4*w+1) (y:=-y) (by linear_combination -2*h)
  omega

#print axioms mordell
#print axioms quadratic

end ThreeCubesResearch.VT.RootThree
