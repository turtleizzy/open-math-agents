import Dec27CRFullHit

/-! The local choices at three, seven and the level primes. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b h H K B C D t z : ℤ} {d p : ℕ}

theorem Frame.level (g : Frame b d h H K B C D t z)
    (pp : p.Prime) (gt : 3<p) (pb : (p:ℤ)∣b) :
    ∃ a : ℤ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^1] → val D t z r ≡ 1 [ZMOD p] := by
  have e : 4*(h^3-b)*1 ≡ h^4+8*b*h+3*0^2 [ZMOD p] := by
    have h4 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (g.f.atB p pp gt pb)
    have hb := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr pb
    rw [←ZMod.intCast_eq_intCast_iff]
    push_cast at h4 ⊢
    rw [h4,hb]
    ring
  simpa only [pow_one] using g.hit pp (by omega) (by decide : 0<1)
    (by rw [pow_one];exact dvd_trans pb (mod_level b d)) (y:=1) (v:=0) (by simpa using e)

def target7 (b : ZMod 7) : ZMod 7 :=
  if b=0 ∨ b=3 then 1 else if b=4 then -1 else 0

private theorem check_seven : ∀ a : ZMod 7,
    4*((seven a)^3-a)*target7 a=(seven a)^4+8*a*seven a+3*0^2 ∧
    (target7 a)^3-a≠0 ∧ (target7 a)^3-a≠3 ∧ (target7 a)^3-a≠4 := by decide +kernel

def GoodSeven (b y : ℤ) : Prop :=
  (y^3-b)%7≠0 ∧ (y^3-b)%7≠3 ∧ (y^3-b)%7≠4

theorem Frame.at_seven (g : Frame b d h H K B C D t z) :
    ∃ a : ℤ, ∀ r : ℤ, r ≡ a [ZMOD ((7:ℕ):ℤ)^1] → GoodSeven b (val D t z r) := by
  let y : ℤ := (target7 b).val
  have e : 4*(h^3-b)*y ≡ h^4+8*b*h+3*0^2 [ZMOD ((7:ℕ):ℤ)^1] := by
    rw [pow_one,←ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [g.f.at7,show (y:ZMod 7)=target7 b by simp [y]]
    exact (check_seven b).1
  obtain ⟨a,ha⟩ := g.hit (by decide) (by decide) (by decide)
    (by simpa using mod_seven b d) e
  refine ⟨a,?_⟩
  intro r hr
  have hz := ha r hr
  rw [pow_one,←ZMod.intCast_eq_intCast_iff] at hz
  have he : ((val D t z r:ℤ):ZMod 7)=target7 b := by simpa [y] using hz
  have h' (q : ℤ) (hq : (target7 b)^3-b≠(q:ZMod 7)) :
      ¬val D t z r^3-b ≡ q [ZMOD ((7:ℕ):ℤ)] := by
    rw [←ZMod.intCast_eq_intCast_iff]
    push_cast
    rwa [he]
  obtain ⟨h₀,h₃,h₄⟩ := (check_seven b).2
  exact ⟨h' 0 (by simpa using h₀),h' 3 (by simpa using h₃),h' 4 (by simpa using h₄)⟩

theorem Frame.nine (g : Frame b d h H K B C D t z) (hb : 9∣b) :
    ∃ a : ℤ, ∀ r : ℤ, r ≡ a [ZMOD ((3:ℕ):ℤ)^2] → (val D t z r^3-b)%27=1 := by
  let y := 1+b/3
  have e : 4*(h^3-b)*y ≡ h^4+8*b*h+3*0^2 [ZMOD ((3:ℕ):ℤ)^2] := by
    have h4 : h ≡ 4*y [ZMOD ((3:ℕ):ℤ)^2] := g.f.nine hb
    rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff] at h4 ⊢
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd b (3^2)).mpr hb
    push_cast at h4 ⊢
    rw [h4,he]
    ring
  obtain ⟨a,ha⟩ := g.hit (by decide) (by decide) (by decide)
    (by unfold modulus;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) e
  refine ⟨a,?_⟩
  intro r hr
  obtain ⟨k,hk⟩ := hb
  obtain ⟨l,hl⟩ := (ha r hr).symm.dvd
  have hz : val D t z r=1+3*(k+3*l) := by
    have hy : y=1+3*k := by unfold y;omega
    norm_num at hl
    linear_combination hl+hy
  have hc : val D t z r^3-b ≡ 1 [ZMOD 27] := by
    let q := k+3*l
    have hq : val D t z r=1+3*q := hz
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨l+q^2+q^3,by rw [hq,hk];unfold q;ring⟩)
  exact hc

#print axioms Frame.level
#print axioms Frame.at_seven
#print axioms Frame.nine

end ThreeCubesResearch.CRSplit.Full
