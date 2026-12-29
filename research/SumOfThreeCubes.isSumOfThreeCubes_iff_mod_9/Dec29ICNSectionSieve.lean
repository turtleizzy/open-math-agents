import Dec29ICNSectionLift

/-! A family of finite sieves for the first pair of norms. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Finset
open scoped Classical

def Compatible (x y z : ℤ) : Prop := Shares (sum x y z) (x+y:ℤ) (y+z:ℤ)

def cast3 (m : ℕ) (x y z : ℤ) : Triple (ZMod m) := (x,y,z)

def Covers (m : ℕ) (s : Finset (Triple (ZMod m))) : Prop :=
  ∀ x y z : ℤ, Compatible x y z → cast3 m x y z ∈ s

def Sift (m : ℕ) (r : ℝ) : Prop :=
  ∃ s : Finset (Triple (ZMod m)), Covers m s ∧ (s.card:ℝ)≤(m:ℝ)^3*r

def allowed (p : ℕ) [NeZero p] := (univ : Finset (Triple (ZMod (p^2)))) \ ban p

variable {p : ℕ} [hp : Fact p.Prime]

theorem allowed_covers : Covers (p^2) (allowed p) := by
  intro x y z h
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro bad
  simp only [ban,raised,ruled,ordset,mem_filter,mem_univ,true_and] at bad
  obtain ⟨⟨ord,no⟩,nz⟩ := bad
  have red : down (cast3 (p^2) x y z)=cast3 p x y z := by simp [cast3,down]
  rw [red] at ord no
  have eq : (p:ℤ) ∣ sum x y z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [cast3,sum] using ord.2.2.2
  have neq : ¬(p:ℤ)^2 ∣ sum x y z := by
    rw [←Int.natCast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [sum,level,cast3] using nz
  obtain ⟨a,b⟩ := ord.units
  apply no
  have h' := Shares.residue (p:=p) h (by simpa using a) (by simpa using b) eq neq
  simpa [okay,cast3] using h'

def factor (p : ℕ) : ℝ := 1-1/(144*(p:ℝ))

theorem factor_pos (p : ℕ) (h : 100≤p) : 0<factor p := by
  unfold factor
  have l : (100:ℝ)≤p := by exact_mod_cast h
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  linarith

theorem sift_prime (ap : p%9=4) (large : 100≤p) : Sift (p^2) (factor p) := by
  refine ⟨allowed p,allowed_covers,?_⟩
  have card : (allowed p).card+(ban p).card=p^6 := by
    unfold allowed
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ]
    simp [Triple,ZMod.card]
    ring
  have b : (p:ℝ)^5≤144*(ban p).card := by exact_mod_cast ban_count ap large
  have c : ((allowed p).card:ℝ)+(ban p).card=(p:ℝ)^6 := by exact_mod_cast card
  have ppos : 0<(p:ℝ) := by exact_mod_cast hp.out.pos
  unfold factor
  push_cast
  rw [mul_sub,mul_one,←mul_div_assoc]
  have simpl : ((p:ℝ)^2)^3*1/(144*p)=(p:ℝ)^5/144 := by field_simp
  rw [simpl]
  linarith

#print axioms allowed_covers
#print axioms sift_prime
end ThreeCubesResearch.ICN.Section
