import Dec30PellGridBlock
import Dec30STMany

/-! A uniform two-binomial lemma and its application to every selected set of primes. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

theorem paint_of_size {p e : ℕ} [hp : Fact p.Prime] (d : 3 ∣ p-1)
    (n : 0< e) (q : 1000000*e^2< p) : Paint p e := by
  obtain ⟨k,dk⟩ := d
  have kp := hp.out.two_le
  intro x y z t i j l m v
  have neq : y/(x*z)≠1/z := by
    intro h
    apply v
    field_simp at h
    exact h.symm
  obtain ⟨u,a,b,hu,ha,hb,g,h⟩ :=
    ST.pair (by omega : 3*k+1=p) n q (by positivity : x*z/t≠0) (by positivity : z/t≠0)
      (div_ne_zero j (mul_ne_zero i l)) (div_ne_zero one_ne_zero l) neq
  refine ⟨u,a,b,hu,ha,hb,?_,?_⟩
  · rw [←g]
    field_simp
  rw [←h]
  field_simp

theorem paint (p e : ℕ) (hp : Nat.Prime p) (q : Range p e) : Paint p e := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,n,w,i⟩ := q
  exact paint_of_size (dvd_trans d i) n (by omega)

theorem simultaneous (nz : n≠0) (ad : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    ∃ s : ℤ, n ∣ s-1 ∧ IsCoprime s (3*n) ∧ (¬Twelve n → s=1) ∧
      ∃ w : Seed n (Scaled (3*n) s), ∀ S : Finset ℕ, (∀ p ∈ S, w.Selected S p) →
       ∀ t : ℕ → ℤ, (∀ p ∈ S, (t p:ZMod p)≠0) →
        ∀ bad : Finset ℚ, Grid n (fun a b c d => Scaled (3*n) s a b c d ∧
          Checks S t a b c d ∧ More S t a b c d ∧ Free bad a c) := by
  obtain ⟨s,i,j,k,w,_⟩ := level nz ad
  exact ⟨s,i,j,k,w,fun S => w.selected S paint
    (scaled_stable (n:=3*n) (dvd_mul_right _ _) (by omega) s)⟩

#print axioms paint_of_size
#print axioms paint
#print axioms simultaneous

end ThreeCubesResearch.PellGrid
