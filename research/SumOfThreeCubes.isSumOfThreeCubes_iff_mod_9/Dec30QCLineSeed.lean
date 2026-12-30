import Dec30QCLineTable

/-! Simultaneous local specifications in the variables of an Eisenstein direction. -/
namespace ThreeCubesResearch.QC

namespace Line

def valid (p : ℕ) (u : Bool) (n a b M : ℤ) : Prop :=
  ((size a b : ℤ) : ZMod p) ≠ 0 ∧
  ((real u a b-2*imag u a b : ℤ) : ZMod p) ≠ 0 ∧
  (special p →
    ((size a b : ℤ) : ZMod (modulus p))=1 ∧
    ((real u a b : ℤ) : ZMod (modulus p))=r0 u ∧
    ((imag u a b : ℤ) : ZMod (modulus p))=s0 u ∧
    ∃ t : ZMod (modulus p), trial u (M:ZMod (modulus p)) t n (weight p)) ∧
  (¬special p →
    (P M (size a b) (imag u a b) : ZMod p)=0 ∧
    ((-3*M*(real u a b+imag u a b) : ℤ) : ZMod p)≠0)

def direction (p : ℕ) (u : Bool) (n : ℤ) (a b m : ZMod (modulus p)) :=
  ∀ A B M : ℤ, (A:ZMod (modulus p))=a → (B:ZMod (modulus p))=b →
    (M:ZMod (modulus p))=m → valid p u n A B M

theorem projects (p : ℕ) : p ∣ modulus p := by
  unfold modulus
  split
  · exact dvd_pow_self _ (by decide)
  · exact dvd_refl _

theorem reduce {p q : ℕ} (hd : p ∣ q) {a b : ℤ} (h : (a : ZMod q)=b) : (a : ZMod p)=b := by
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at h ⊢
  exact dvd_trans (by exact_mod_cast hd) h

variable {p : ℕ} [Fact p.Prime]

theorem small_seed (hs : special p) {u : Bool} {n : ℤ} (hn : fits u (n:ZMod 27).val) :
    ∃ a b m : ZMod (modulus p), direction p u n a b m := by
  obtain ⟨m,t,he⟩ := table_small hs u n (by intro e; rw [e]; exact hn)
  refine ⟨1,0,m,?_⟩
  intro a b M ha hb hM
  have h₁ : ((size a b : ℤ) : ZMod (modulus p))=1 := by
    unfold size
    push_cast
    simp [ha,hb]
  have h₂ : ((real u a b : ℤ) : ZMod (modulus p))=r0 u := by
    rw [←initial_r]
    cases u <;> simp [real,im,re,ha,hb]
  have h₃ : ((imag u a b : ℤ) : ZMod (modulus p))=s0 u := by
    rw [←initial_s]
    cases u <;> simp [imag,im,re,ha,hb]
  refine ⟨?_,?_,fun _ => ⟨h₁,h₂,h₃,t,by rwa [hM]⟩,fun h => (h hs).elim⟩
  · rw [reduce (projects p) (b:=1) (by simpa using h₁)]
    simp
  · have hk : ((real u a b-2*imag u a b : ℤ) : ZMod (modulus p))=1 := by
      rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,h₂,h₃]
      cases u <;> simp only [s0,r0,Bool.false_eq_true,if_true,if_false] <;> ring
    rw [reduce (projects p) (b:=1) (by simpa using hk)]
    simp

theorem large_seed (hs : ¬ special p) (u : Bool) (n : ℤ) :
    ∃ a b m : ZMod (modulus p), direction p u n a b m := by
  have eq : modulus p=p := if_neg (by unfold special at hs; tauto)
  have ht : (3:ZMod p)≠0 := by
    intro h
    have hp : p.Prime := Fact.out
    have d := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    exact hs (Or.inr (Or.inl ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p d |>.resolve_left hp.ne_one)))
  obtain ⟨a,b,m,r⟩ := good_ram hs u
  unfold direction
  rw [eq]
  refine ⟨a,b,m,?_⟩
  intro A B M ha hb hm
  refine ⟨?_,?_,fun h => (hs h).elim,fun _ => ⟨?_,?_⟩⟩
  · simpa [size,ha,hb] using r.sz
  · cases u <;> simpa [real,imag,re,im,ha,hb] using r.tilt
  · cases u <;> simp only [P,size,imag,re,im,Bool.false_eq_true,if_false,if_true] at *
    all_goals
      push_cast
      rw [ha,hb,hm]
      exact sub_eq_zero.mpr r.zero
  · have h := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht) r.unit) r.sum
    cases u <;> simpa [real,imag,re,im,ha,hb,hm] using h

theorem seed (p : ℕ) [Fact p.Prime] {u : Bool} {n : ℤ}
    (hn : fits u (n:ZMod 27).val) :
    ∃ a b m : ZMod (modulus p), direction p u n a b m := by
  by_cases h : special p
  · exact small_seed h hn
  · exact large_seed h u n

#print axioms seed

end Line

end ThreeCubesResearch.QC
