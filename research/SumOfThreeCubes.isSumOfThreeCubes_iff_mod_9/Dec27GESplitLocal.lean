import Dec27GESplitInt

/-! Local calculations on the quadratic split progression, including the
normalization at levels with valuation two or three at three. -/
namespace ThreeCubesResearch.GESplit

theorem residue_I {n u z T : ℤ} (hp : 9∣n-u^3-7) (he : eqn n u z T=0) :
    9∣n-z^3-7 := by
  obtain ⟨r,hr⟩ := hp
  have hz : 3∣z-u := by
    refine ⟨-T^2-4*n*u+u^4-(9+12*r)*(z-u),?_⟩
    unfold eqn at he
    linear_combination he-4*(z-u)*hr
  obtain ⟨v,hv⟩ := hz
  rw [show z=u+3*v by omega]
  refine ⟨r-u^2*v-3*u*v^2-3*v^3,?_⟩
  linear_combination hr

theorem residue_II {k U z t : ℤ} (hk : 3∣k-1)
    (he : eqn (9*k) (3*U) z (3*t)=0) :
    3∣z ∧ 27∣9*k-z^3-9 := by
  obtain ⟨r,hr⟩ := hk
  rw [show k=1+3*r by omega] at he ⊢
  have hz : 3∣z := by
    refine ⟨-t^2-3*U^4-8*(1+3*r)*U-(1+4*r-4*U^3)*z,?_⟩
    unfold eqn at he
    apply mul_left_cancel₀ (show (9:ℤ)≠0 by decide)
    linear_combination he
  refine ⟨hz,?_⟩
  obtain ⟨v,rfl⟩ := hz
  exact ⟨r-v^3,by ring⟩

theorem residue_III {k U z t : ℤ} (hk : 9∣k-4) (hu : 3∣U-1)
    (ht : 3∣t^2-1) (he : eqn (27*k) (3*U) z (9*t)=0) :
    9∣z ∧ 243∣27*k-z^3-108 := by
  obtain ⟨l,hl⟩ := hk
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := ht
  rw [show k=4+9*l by omega] at he ⊢
  rw [show U=1+3*r by omega] at he
  let a := 1+4*(l-r-3*r^2-3*r^3)
  let b := s+24*l*r+8*l+9*r^4+12*r^3+6*r^2+12*r+4
  have h : (1+3*a)*z+9*b=0 := by
    unfold eqn at he
    dsimp [a,b]
    apply mul_left_cancel₀ (show (81:ℤ)≠0 by decide)
    linear_combination he-243*hs
  have hz : 9∣z := by
    refine ⟨a^2*z-(1-3*a)*b,?_⟩
    linear_combination (1-3*a)*h
  refine ⟨hz,?_⟩
  obtain ⟨v,rfl⟩ := hz
  exact ⟨l-3*v^3,by ring⟩

def chooseU (n : ZMod 7) : ZMod 7 :=
  if n=0 ∨ n=4 then 1 else if n=3 then 3 else 0

theorem residue_seven : ∀ n : ZMod 7, n-chooseU n ^ 3≠0 ∧
    ∀ z : ZMod 7, eqn n (chooseU n) z 0=0 →
      n-z^3=1 ∨ n-z^3=2 ∨ n-z^3=5 ∨ n-z^3=6 := by
  unfold eqn chooseU
  decide

#print axioms residue_I
#print axioms residue_II
#print axioms residue_III
#print axioms residue_seven
end ThreeCubesResearch.GESplit
