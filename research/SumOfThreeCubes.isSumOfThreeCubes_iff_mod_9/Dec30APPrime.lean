import Dec30APSift

/-! Simultaneous splitting, non-splitting and a long period. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

open Sieve

variable {R C B K : ℕ} {E : ℕ → ℕ → Prop} {J : ℝ}

theorem joint_cost (u : 0< L) (i : 3 ∣ L) (n : 0 ∉ T) (v : Outside T m) (g : Large L S) (r : Rare E J)
    (t : ∀ p, Event L T m p → B< p → Covered E C p) (k : 0< K) :
    weight T * Real.log 2/(3*L.totient) * rho S ≤
     (J/K^2 + 192*((C:ℝ)+1)*K*rho S^2 + rho S^2)*65536 := by
  have a := g.primes
  have w : ∀ q ∈ S, Nat.Prime q ∧ q.Coprime L := by
    intro q z
    obtain ⟨l,b⟩ := g q z
    exact ⟨l,l.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt u (by omega))⟩
  have j := sifted u i n v w
  have jp := r.1
  have w0 := positive T
  have l := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have p : weight T * Real.log 2/(3*L.totient) * rho S ≤
      weight T * (2/(3*(L.totient:ℝ)) * (∏ q ∈ S, loss q)) * Real.log 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lower_loss g)
        (show 0≤2/(3*(L.totient:ℝ)) by positivity)) w0.le) l)
    exact le_of_eq (by ring)
  apply p.trans
  apply j.power_le (by positivity)
  let x := 64*((C:ℝ)+1+K)*modulus S
  have wp := rho_pos a
  filter_upwards [absorb (w:=rho S^2) (x:=x) (by positivity),eventually_ge_atTop B,
    eventually_ge_atTop 2] with R h b n
  apply (partition a r (A:=Sift L T m S) (fun _ y => ⟨y.1.1.1,y.2⟩)
    (fun _ e => t _ e.1) k b n).trans
  push_cast
  unfold x at h
  linarith only [h]

#print axioms joint_cost

theorem select_joint (u : 0< L) (i : 3 ∣ L) (n : 0 ∉ T) (v : Outside T m) (r : Rare E J) (C B : ℕ) :
    ∃ p : ℕ, Event L T m p ∧ B< p ∧ ¬Covered E C p := by
  by_contra! t
  have a : (0:ℝ)< L.totient := by exact_mod_cast Nat.totient_pos.mpr u
  have j := Real.log_pos (by norm_num : (1:ℝ)<2)
  have w0 := positive T
  let η := weight T * Real.log 2/(3*L.totient)/(3*65536)
  obtain ⟨S,K,g,k,z⟩ := tune L r.1 (by positivity : 0<192*((C:ℝ)+1))
    (show 0<η by unfold η; positivity)
  have w := joint_cost u i n v g r (C:=C) (B:=B) t k
  have l : 3*η*rho S*65536=weight T * Real.log 2/(3*L.totient)*rho S := by
    unfold η
    ring
  linarith only [w,l,z]

theorem joint_prime (F : ℕ → ℕ) (w : 1≤ B)
    (h : ∀ j, 0< j → 0< F j ∧ F j≤ B^j) (u : 0< L) (i : 3 ∣ L)
    (n : 0 ∉ T) (v : Outside T m) (C D : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ D< p ∧ (p:ZMod L)=1 ∧
      (∀ j : ℕ, j ∣ p-1 → p ∣ F j → C^2*p < j^2) ∧
      Forced T p ∧ ∀ y : ZMod p, y^3≠m := by
  obtain ⟨p,⟨⟨a,b,e⟩,j0⟩,d,g⟩ := select_joint u i n v (seq_rare F w h) C D
  have z : 1≡p [MOD L] := (Nat.modEq_iff_dvd' a.one_le).mpr b
  exact ⟨p,a,d,by simpa using (ZMod.natCast_eq_natCast_iff p 1 L).mpr z.symm,
    fun j y x => lt_of_not_ge fun f => g ⟨j,y,f,x⟩,j0,e⟩

#print axioms select_joint
#print axioms joint_prime
end

end ThreeCubesResearch.AP
