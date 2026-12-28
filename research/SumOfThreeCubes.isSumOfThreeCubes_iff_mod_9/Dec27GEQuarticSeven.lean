import Dec27GEQuarticSquare

/-! The global square condition on the split lattice forces an extra test at seven. -/
namespace ThreeCubesResearch.Dec27GE.Quartic
open ThreeCubesResearch.GUSplit

set_option maxHeartbeats 1000000 in
theorem seven (E C R D W : ZMod 7)
    (rt : E^4+6*C*E^2+8*R*E-3*C^2=0) (s : 2*R+D^3=3*C*W)
    (d : D=0 → R=0 ∨ C+2*W^2=0) :
    C^3+R*(R+D^3)≠4 ∧ C^3+R*(R+D^3)≠2 := by
  have test : ∀ E C R D : ZMod 7,
      E^4+6*C*E^2+8*R*E-3*C^2=0 →
      (C=0 → 2*R+D^3=0) → (D=0 → R=0 ∨ 9*C^3+8*R^2=0) →
      C^3+R*(R+D^3)≠4 ∧ C^3+R*(R+D^3)≠2 := by decide
  apply test _ _ _ _ rt
  · intro h
    rw [s,h]
    ring
  intro hd
  rcases d hd with h|h
  · exact Or.inl h
  right
  have hs : 2*R=3*C*W := by simpa [hd] using s
  linear_combination 2*(2*R+3*C*W)*hs+9*C^2*h


theorem obstruction {b c d h v a m : ℤ} {t : ℚ} (rt : Root h b v t)
    (e : 4*m=Level b c d h) (hm : m%9=3) (hc : CubeFree4 m)
    (ev : 2*v+d^3*h=3*b*c) (ea : d*a=3*(b+2*h*c^2)) :
    m%7≠4 ∧ m%7≠2 := by
  obtain ⟨H,E,hH,hE⟩ := square rt e hm hc
  subst h
  have ec := level_product (u:=v+d^3*H^2) (v:=v) (b:=b) (c:=c) (d:=d) (h:=H^2)
    (by linear_combination ev) (by ring)
  have em : m=b^3+(H*v)*(H*v+(d*H)^3) := by
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
    linear_combination e+ec
  have es : 2*(H*v)+(d*H)^3=3*b*(H*c) := by linear_combination H*ev
  have ed : d*H*a=3*H*(b+2*(H*c)^2) := by linear_combination H*ea
  have rt' := congrArg (fun x : ℤ => (x:ZMod 7)) hE
  have es' := congrArg (fun x : ℤ => (x:ZMod 7)) es
  have ed' := congrArg (fun x : ℤ => (x:ZMod 7)) ed
  have em' := congrArg (fun x : ℤ => (x:ZMod 7)) em
  push_cast at rt' es' ed' em'
  have hs : (m:ZMod 7)≠4 ∧ (m:ZMod 7)≠2 := by
    rw [em']
    apply seven (E:ZMod 7) _ _ _ (H*c) rt' es'
    intro he
    rw [he,zero_mul] at ed'
    have test : ∀ x y : ZMod 7, 3*x*y=0 → x=0 ∨ y=0 := by decide
    rcases test _ _ ed'.symm with h|h
    · exact Or.inl (by rw [h,zero_mul])
    exact Or.inr h
  constructor
  · intro he
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (m-4) 7).mpr (by omega)
    push_cast at h
    exact hs.1 (sub_eq_zero.mp h)
  · intro he
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (m-2) 7).mpr (by omega)
    push_cast at h
    exact hs.2 (sub_eq_zero.mp h)

end ThreeCubesResearch.Dec27GE.Quartic
#print axioms ThreeCubesResearch.Dec27GE.Quartic.obstruction
#print axioms ThreeCubesResearch.Dec27GE.Quartic.seven
