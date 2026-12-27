import Dec27CubicPellBound

/-! Division in a fixed norm fiber yields a cubic unit in any principal congruence class of 1. -/
namespace ThreeCubesResearch.ReciprocalPlane

def p₀ (d r s t x y z : ℤ) := r*x+d*s*z+d*t*y
def p₁ (d r s t x y z : ℤ) := r*y+s*x+d*t*z
def p₂ (r s t x y z : ℤ) := r*z+s*y+t*x

theorem norm_mul (d r s t x y z : ℤ) :
    norm d (p₀ d r s t x y z) (p₁ d r s t x y z) (p₂ r s t x y z) =
      norm d r s t * norm d x y z := by
  unfold p₀ p₁ p₂ norm
  ring

def UnitMod (d m x y z : ℤ) : Prop :=
  norm d x y z=1 ∧ m∣x-1 ∧ m∣y ∧ m∣z

variable {d m r s t x y z k : ℤ}

private theorem quotient (hn : norm d r s t=k) (hk : k≠0)
    (hn' : norm d x y z=k) (hne : (r,s,t)≠(x,y,z))
    (hr : k*m∣x-r) (hs : k*m∣y-s) (ht : k*m∣z-t) :
    ∃ a b c : ℤ, UnitMod d m a b c ∧ (b≠0 ∨ c≠0) := by
  obtain ⟨i,hi⟩ := hr
  obtain ⟨j,hj⟩ := hs
  obtain ⟨l,hl⟩ := ht
  let R := r^2-d*s*t
  let S := d*t^2-r*s
  let T := s^2-r*t
  let a := 1+m*p₀ d R S T i j l
  let b := m*p₁ d R S T i j l
  let c := m*p₂ R S T i j l
  have ex : p₀ d r s t a b c=x := by
    unfold a b c p₀ p₁ p₂ R S T
    unfold norm at hn
    linear_combination m*i*hn-hi
  have ey : p₁ d r s t a b c=y := by
    unfold a b c p₀ p₁ p₂ R S T
    unfold norm at hn
    linear_combination m*j*hn-hj
  have ez : p₂ r s t a b c=z := by
    unfold a b c p₀ p₁ p₂ R S T
    unfold norm at hn
    linear_combination m*l*hn-hl
  have e := norm_mul d r s t a b c
  rw [ex,ey,ez,hn,hn'] at e
  have hu : norm d a b c=1 := mul_left_cancel₀ hk (e.symm.trans (mul_one _).symm)
  refine ⟨a,b,c,⟨hu,⟨_,add_sub_cancel_left 1 _⟩,dvd_mul_right _ _,dvd_mul_right _ _⟩,?_⟩
  by_contra! h
  have ha : a=1 := by
    apply (Odd.pow_inj (by decide : Odd 3)).mp
    simpa [norm,h.1,h.2] using hu
  apply hne
  rw [←ex,←ey,←ez,ha,h.1,h.2]
  simp [p₀,p₁,p₂]

open Set in
theorem cubic_pell (hd : Noncube d) (hm : m≠0) :
    ∃ a b c : ℤ, UnitMod d m a b c ∧ (b≠0 ∨ c≠0) := by
  obtain ⟨k,hk,h⟩ := infinite_fiber hd
  let M := (k*m).natAbs
  have : NeZero M := ⟨Int.natAbs_ne_zero.mpr (mul_ne_zero hk hm)⟩
  let f : ℤ × ℤ × ℤ → ZMod M × ZMod M × ZMod M := fun p => (p.1,p.2.1,p.2.2)
  obtain ⟨⟨r,s,t⟩,hn,⟨x,y,z⟩,hn',hne,he⟩ :=
    h.exists_ne_map_eq_of_mapsTo (mapsTo_univ f _) finite_univ
  have dv {u v : ℤ} (hu : (u:ZMod M)=v) : k*m∣v-u :=
    Int.natAbs_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub u v M).mp hu)
  rw [Prod.ext_iff,Prod.ext_iff] at he
  exact quotient hn hk hn' hne (dv he.1) (dv he.2.1) (dv he.2.2)

#print axioms cubic_pell
#print axioms norm_mul
end ThreeCubesResearch.ReciprocalPlane
