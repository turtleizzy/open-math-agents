import Dec30QCLinePrimitive

/-! Integral frames meeting all the chosen specifications with arbitrarily large parameters. -/
namespace ThreeCubesResearch.QC

namespace Line

def ready (s : Finset ℕ) (u : Bool) (n a b M : ℤ) :=
  Frame M (size a b) (real u a b) (imag u a b) ∧
  (∃ x y z : ℤ, Row M (size a b) (real u a b) (imag u a b) x y z) ∧
  ∀ p ∈ s, valid p u n a b M

variable {s : Finset ℕ} {u : Bool} {n : ℤ}

theorem fit_all (hs : ∀ p ∈ s, p.Prime) (h₃ : 3 ∈ s)
    (a₀ b₀ m₀ : ∀ p, ZMod (modulus p)) (hd : ∀ p ∈ s, direction p u n (a₀ p) (b₀ p) (m₀ p))
    (l : ℕ) :
    ∃ a b : ℤ, (l:ℤ)<a ∧ (l:ℤ)<b ∧ ∀ w : ℕ, ∃ M : ℤ, (w:ℤ)<M ∧ ready s u n a b M := by
  obtain ⟨a,ha,ea,_⟩ := choose_dir hs a₀ l 1 one_ne_zero (fun _ => 0)
  have ha₀ : a ≠ 0 := by omega
  obtain ⟨b,hb,eb,ab⟩ := choose_dir hs b₀ l a ha₀ (fun _ => 1)
  let N := size a b
  let K := real u a b-2*imag u a b
  have nk (p : ℕ) (hp : p ∈ s) : (N:ZMod p)≠0 ∧ (K:ZMod p)≠0 := by
    obtain ⟨v,hv⟩ := ZMod.intCast_surjective (m₀ p)
    have h := hd p hp a b v (ea p hp) (eb p hp) hv
    exact ⟨h.1,h.2.1⟩
  have nz : N≠0 := fun e => (nk 3 h₃).1 (by rw [e]; simp)
  have kz : K≠0 := fun e => (nk 3 h₃).2 (by rw [e]; simp)
  have hv (p : ℕ) (hp : p.Prime) : admiss u a b p := by
    by_cases h : p ∈ s
    · exact ⟨fun e => (nk p h).1 e.1,fun e => ((nk p h).1 e).elim⟩
    let : Fact p.Prime := ⟨hp⟩
    apply admiss_away _ (by rintro rfl; contradiction)
    intro he
    simpa using ab p hp h he
  refine ⟨a,b,ha,hb,?_⟩
  intro w
  let aux (p : ℕ) : ℤ := if (N:ZMod p)=0 then 1 else 0
  obtain ⟨M,hM,eM,res⟩ := choose_dir hs m₀ w (N*K) (mul_ne_zero nz kz) aux
  have hm (p : ℕ) (hp : p.Prime) (he : (N:ZMod p)=0) : (M:ZMod p)=1 := by
    rw [res p hp (fun h => (nk p h).1 he) (by rw [Int.cast_mul,he,zero_mul])]
    simp [aux,he]
  have hk (p : ℕ) (hp : p.Prime) (he : (K:ZMod p)=0) : (M:ZMod p)=0 := by
    have hne : (N:ZMod p)≠0 := fun hn => (hv p hp).1 ⟨hn,he⟩
    rw [res p hp (fun h => (nk p h).2 he) (by rw [Int.cast_mul,he,mul_zero])]
    simp [aux,hne]
  obtain ⟨hf,hc⟩ := cop_frame u nz hv hm hk
  exact ⟨M,hM,hf,row_exists hf hc,fun p hp => hd p hp _ _ _ (ea p hp) (eb p hp) (eM p hp)⟩

theorem choose_frame (hs : ∀ p ∈ s, p.Prime) (h₃ : 3 ∈ s)
    (hn : fits u (n:ZMod 27).val) (l : ℕ) :
    ∃ a b : ℤ, (l:ℤ)<a ∧ (l:ℤ)<b ∧ ∀ w : ℕ, ∃ M : ℤ, (w:ℤ)<M ∧ ready s u n a b M := by
  have h (p : ℕ) : ∃ a b m : ZMod (modulus p), p ∈ s → direction p u n a b m := by
    by_cases hp : p ∈ s
    · let : Fact p.Prime := ⟨hs p hp⟩
      obtain ⟨a,b,m,e⟩ := seed p hn
      exact ⟨a,b,m,fun _ => e⟩
    · exact ⟨0,0,0,fun h => (hp h).elim⟩
  choose a b m hd using h
  exact fit_all hs h₃ a b m hd l

#print axioms fit_all
#print axioms choose_frame

end Line

end ThreeCubesResearch.QC
