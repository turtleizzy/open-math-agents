import Dec30QCLineCRT

/-! Controlling the primitive direction at primes outside the chosen set. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {p : ℕ} [Fact p.Prime]

theorem primitive_mod {a b : ZMod p} (u : Bool) (h₃ : (3 : ZMod p) ≠ 0)
    (h : a=0 → b=1) (n : size a b=0) : imag u a b≠0 := by
  intro e
  have eq := size_cube u a b
  rw [n,e] at eq
  have r : real u a b=0 := by simpa using eq
  have k : im a b=0 := by
    cases u
    · exact e
    · simp [real,imag] at r e
      rwa [e,sub_zero] at r
  have ha : a ≠ 0 := by
    intro q
    simp [size,q,h q] at n
  have hb : b ≠ 0 := by
    intro q
    simp [size,q,ha] at n
  have hd := (mul_eq_zero.mp k).resolve_left (mul_ne_zero (mul_ne_zero h₃ ha) hb)
  have he : a=b := sub_eq_zero.mp hd
  exact (pow_ne_zero 2 hb) (by unfold size at n; rw [he] at n; linear_combination n)

variable {M N R S : ℤ}

theorem tilt_mod (hs : R^2-R*S+S^2=N^3)
    (h₃ : (3 : ZMod p) ≠ 0) (hn : (N:ZMod p)=0) (hv : (S:ZMod p)≠0) :
    ((R-2*S : ℤ):ZMod p)≠0 := by
  intro h
  have e := congrArg (fun z : ℤ => (z:ZMod p)) hs
  push_cast at e h
  rw [hn,sub_eq_zero.mp h] at e
  exact (mul_ne_zero h₃ (pow_ne_zero 2 hv)) (by linear_combination e)

def admiss (u : Bool) (a b : ℤ) (p : ℕ) : Prop :=
    ¬(((size a b : ℤ):ZMod p)=0 ∧ ((real u a b-2*imag u a b : ℤ):ZMod p)=0) ∧
    (((size a b : ℤ):ZMod p)=0 → (3:ZMod p)≠0 ∧ ((imag u a b : ℤ):ZMod p)≠0)

theorem admiss_away {a b : ℤ} (u : Bool) (hp : p≠3)
    (h : (a:ZMod p)=0 → (b:ZMod p)=1) : admiss u a b p := by
  have ht : (3:ZMod p)≠0 := by
    intro e
    have d := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using e)
    exact hp ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p d |>.resolve_left (Fact.out : p.Prime).ne_one)
  have hs (hn : ((size a b : ℤ):ZMod p)=0) : ((imag u a b : ℤ):ZMod p)≠0 := by
    unfold size at hn
    push_cast at hn
    have e := primitive_mod u ht h hn
    cases u <;> simpa [imag,re,im] using e
  exact ⟨fun e => tilt_mod (size_cube u a b) ht e.1 (hs e.1) e.2,fun e => ⟨ht,hs e⟩⟩

theorem cop_frame {a b : ℤ} (u : Bool)
    (hn : size a b≠0)
    (hv : ∀ p, p.Prime → admiss u a b p)
    (hm : ∀ p : ℕ, p.Prime → ((size a b : ℤ):ZMod p)=0 → (M:ZMod p)=1)
    (hk : ∀ p : ℕ, p.Prime → ((real u a b-2*imag u a b : ℤ):ZMod p)=0 → (M:ZMod p)=0) :
    Frame M (size a b) (real u a b) (imag u a b) ∧
    IsCoprime (real u a b-imag u a b-3*M^3) (imag u a b-3*M^3) := by
  refine ⟨⟨size_cube _ _ _,hn,pair_cop ?_⟩,pair_cop ?_⟩
  · intro p hp h
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨h₃,hs⟩ := (hv p hp).2 h
    rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat,hm p hp h,mul_one]
    exact mul_ne_zero h₃ hs
  · intro p hp h k
    let : Fact p.Prime := ⟨hp⟩
    have e : ((real u a b-2*imag u a b : ℤ):ZMod p)=0 := by
      push_cast at h k ⊢
      linear_combination h-k
    have eq := congrArg (fun z : ℤ => (z:ZMod p)) (size_cube u a b)
    have f := hk p hp e
    push_cast at h k eq
    have hs : ((imag u a b : ℤ):ZMod p)=0 := by simpa [f] using k
    have hr : ((real u a b : ℤ):ZMod p)=0 := by simpa [f,hs] using h
    have hz : ((size a b : ℤ):ZMod p)=0 := by simpa [hs,hr] using eq.symm
    exact (hv p hp).1 ⟨hz,e⟩

#print axioms admiss_away
#print axioms cop_frame

end Line

end ThreeCubesResearch.QC
