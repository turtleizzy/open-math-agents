import Dec29StrideGrowth
import Dec29StrideReady

/-! The explicit modulus delivers the required simultaneous rates at the primes. -/
namespace ThreeCubesResearch.Stride

variable {s : Path} {n : ℤ} {e p : ℕ}

theorem Slim.width (g : Slim s.T) (q : ∀ j, s.q j=(modulus j:ℤ)) (he : 0< e) :
    ∃ J, ∀ j ≥ J, Width (j/e/1000000000000) (s.step j) := by
  let c := e * 10000000000000
  have hc : 0 < c := Nat.mul_pos he (by decide)
  obtain ⟨K,w⟩ := g c hc
  refine ⟨max K ((c+4)*c),?_⟩
  intro j hj
  have k := le_trans (le_max_left _ _) hj
  have b := le_trans (le_max_right _ _) hj
  have h : c+4 ≤ j/c := (Nat.le_div_iff_mul_le hc).mpr b
  apply (Slim.step_one hc b (q j) (w j k) (w (j+1) (by omega))).mono
  have l : 4≤ j/c := by omega
  unfold c at l ⊢
  rw [←Nat.div_div_eq_div_mul] at l ⊢
  omega

def Double (T : ℕ → Vec) (n : ℤ) : Prop :=
  ∃ J, ∀ j ≥ J, (modulus j:ℤ)^2 ∣ cube (T j)-n

theorem Slim.rate (g : Slim s.T) (q : ∀ j, s.q j=(modulus j:ℤ)) (d : Double s.T n)
    (he : 0< e) (a : ∀ j, p^(j/e) ∣ modulus j) :
    ∃ J, Rate s n p e J := by
  obtain ⟨K,b⟩ := g.width q he
  obtain ⟨M,l⟩ := d
  have vv (j : ℕ) : (p:ℤ)^(j/e) ∣ (modulus j:ℤ) := by exact_mod_cast a j
  refine ⟨max K M,he,?_,?_,?_,?_,fun j hj => b j (by omega)⟩
  · intro j _
    rw [q]
    exact_mod_cast (modulus_pos j).ne'
  · intro j _
    rw [q,q]
    exact Int.natCast_dvd_natCast.mpr (modulus_dvd (Nat.le_succ _))
  · intro j _
    rw [q]
    exact vv j
  intro j hj
  rw [q]
  exact (mul_dvd_mul_left _ (vv j)).trans (by rw [←pow_two]; exact l j (by omega))

theorem Slim.precise (g : Slim s.T) (q : ∀ j, s.q j=(modulus j:ℤ)) (d : Double s.T n) :
    Precise s n := by
  constructor
  · obtain ⟨I,a⟩ := g.rate q d (by decide : 0<1) (p:=2) (fun j => by simpa using dyadic j)
    obtain ⟨K,b⟩ := g.size
    refine ⟨max I K,⟨a.pos,fun j h => a.nz j (by omega),fun j h => a.chain j (by omega),
      fun j h => a.power j (by omega),fun j h => a.surplus j (by omega),
      fun j h => a.width j (by omega)⟩,fun j h => b j (by omega)⟩
  intro l hl
  cases l with
  | zero => exact False.elim (hl.ne_zero rfl)
  | succ l => exact ⟨2^(l+1),g.rate q d (by positivity) (every l)⟩

#print axioms Slim.precise

end ThreeCubesResearch.Stride
