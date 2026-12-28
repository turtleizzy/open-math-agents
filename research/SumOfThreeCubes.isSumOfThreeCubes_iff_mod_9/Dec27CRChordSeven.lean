import Dec27CRChordBase

/-! At seven a nonzero first parameter replaces the two missing
classes of a binary sum. -/
namespace ThreeCubesResearch.CubicReturn.Chord

def slope (s u h : ℤ) :=
  -6*s*gap s u h*(1+2*u*s*h)+12*u*s*(center s u h^2-1)

theorem step (s u h z : ℤ) :
    value s u (h+z)=value s u h+slope s u h*z+z^2*
      (3*s*((1+2*u*s*h+u*s*z)^2-2*u*s*gap s u h)+
        4*(u*s)^2*(3*center s u h+u*s*z)) := by
  unfold value slope mark gap center
  ring

theorem congr {s u h a b c m : ℤ} (hs : s ≡ a [ZMOD m])
    (hu : u ≡ b [ZMOD m]) (hh : h ≡ c [ZMOD m]) :
    value s u h ≡ value a b c [ZMOD m] ∧
    gap s u h ≡ gap a b c [ZMOD m] ∧
    mark s u h ≡ mark a b c [ZMOD m] := by
  have hc := (((hu.mul hs).mul hh).add_left 1)
  have hd := hu.sub (hh.mul hc)
  have hm := ((hu.pow 2).mul hs).add hc
  exact ⟨(((((hs.pow 3).add ((hs.mul_left 3).mul (hd.pow 2))).add
    ((hc.pow 3).mul_left 4)).add_right 4).sub (hm.mul_left 12)),hd,hm⟩

private theorem table :
    ∀ n : ZMod 7, ∃ s h : ZMod 7,
    let c := 1+s*h
    let d := 1-h*c
    let m := s+c
    s^3+3*s*d^2+4*c^3+4-12*m=4*n ∧
      -6*s*d*(1+2*s*h)+12*s*(c^2-1)≠0 ∧ m≠0 := by
  decide +kernel

theorem seven (n : ℤ) (k : ℕ) :
    ∃ s h : ℤ, value s 1 h ≡ 4*n [ZMOD (7:ℤ)^(k+1)] ∧
      ¬ 7 ∣ mark s 1 h := by
  obtain ⟨a,b,he,hs,hm⟩ := table n
  let S : ℤ := a.val
  let H : ℤ := b.val
  have ea : (S:ZMod 7)=a := by simp [S]
  have eb : (H:ZMod 7)=b := by simp [H]
  have h0 : ((7:ℕ):ℤ)∣value S 1 H-4*n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    unfold value mark gap center
    push_cast
    rw [ea,eb]
    simpa using sub_eq_zero.mpr he
  have hc (h : ℤ) (eq : h ≡ H [ZMOD (7:ℕ)]) : IsCoprime ((7:ℕ):ℤ) (slope S 1 h) := by
    apply CRSplit.cp_cast (by decide)
    unfold slope gap center
    push_cast
    rw [(ZMod.intCast_eq_intCast_iff _ _ 7).mpr eq,ea,eb]
    simpa using hs
  obtain ⟨h,eq,hv⟩ := CRSplit.lift_root (fun h => value S 1 h-4*n) (slope S 1)
    (fun x y => by
      rw [step]
      exact ⟨3*S*((1+2*1*S*x+1*S*y)^2-2*1*S*gap S 1 x)+
        4*(1*S)^2*(3*center S 1 x+1*S*y),by ring⟩) h0 hc k
  refine ⟨S,h,Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa using hv)),?_⟩
  intro dv
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr dv
  unfold mark center at h1
  push_cast at h1
  rw [(ZMod.intCast_eq_intCast_iff _ _ 7).mpr eq,ea,eb] at h1
  exact hm (by simpa using h1)

#print axioms step
#print axioms congr
#print axioms seven

end ThreeCubesResearch.CubicReturn.Chord
