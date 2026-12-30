import Dec30HAPoleBlock

/-! Two pole primes force the full three-halves height on every multiplicative scale, allowing changes of representatives. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y U V R : Vec} {t : ℤ}
open Grid
variable {p : Table} {L : ℕ}

theorem Anchor.poles_sharp (x : Anchor n) (v : Rich x.D 2) :
    ∃ (C : ℤ) (H : ℕ), 0 < C ∧
      ∀ r : ℕ, 1 < r → ∃ q : ℕ, r ≤ q ∧ q ≤ H*r ∧ Cut x.D q 1 q ∧
        ∀ X, Hit n x.points q X → (q:ℤ)^3 ≤ C*sz X^2 := by
  obtain ⟨Z⟩ := probe n x.D x.A
  obtain ⟨p,t,w,e⟩ := v.table (m:=1)
  let W := overhead 1 p
  have c := Z.cap_pos x.good
  have h : 0 < W := t.overhead
  have hi : (1:ℤ) ≤ W := by exact_mod_cast h
  let C := 16*Z.cap*(W:ℤ)^4
  refine ⟨C,2*W,by unfold C;positivity,?_⟩
  intro r l
  obtain ⟨L,d,z⟩ := dyadic_step (Nat.mul_pos h (by omega : 0 < r))
  let q (a b) := block 1 L p a b
  let K := (2:ℤ)^L
  have ki : 1 ≤ K := by unfold K; exact one_le_pow₀ (by decide)
  have lb (a b) (s : Near 1 a b) : K ≤ (W:ℤ)*(q a b) := by unfold K;exact_mod_cast t.lower (L:=L) s
  have hp (a) : r ≤ q a a :=
    Nat.le_of_mul_le_mul_left (d.trans (t.lower (identical a 1))) h
  have r1 (a) : 1 < q a a := l.trans_le (hp a)
  by_contra! bad
  have b (a) : ∃ X, Hit n x.points (q a a) X ∧ C*sz X^2 < K^3 := by
    have f := pole_block t w L a a
    have j : q a a ≤ 2^L := block_upper ..
    obtain ⟨X,u,m⟩ := bad _ (hp a) (j.trans (z.trans_eq (mul_assoc ..).symm)) f
    have y : (q a a:ℤ) ≤ K := by unfold K;exact_mod_cast j
    exact ⟨X,u,m.trans_le (pow_le_pow_left₀ (by positivity) y _)⟩
  choose X hit small using b
  have nz (a) := hit_positive (pole_block t w L a a) (r1 a) (hit a)
  have lcl (a b) (s : Near 1 a b) : Z.read (X a) = Z.read (X b) := by
    apply Z.equal (pole_block t w L a b)
    · exact Hit.down x.row (hit a) (t.pos ..) (block_dvd ..)
    · rw [block_comm]
      exact Hit.down x.row (hit b) (t.pos ..) (block_dvd ..)
    · exact small_edge (zero_lt_one.trans_le ki) c hi (nz a) (small a) (lb a b s)
    exact small_edge (zero_lt_one.trans_le ki) c hi (nz b) (small b) (lb a b s)
  let y (j : ℕ) : Point := fun _ => j
  have eq (j : ℕ) : Z.read (X (y 0)) = Z.read (X (y j)) := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih.trans (lcl _ _ (fun _ _ => by simp [y];omega))
  have o := t.opposite t (i:=0) (by decide) (x:=y 0) (y:=y L) (L:=L) rfl rfl
    (fun _ a _ b r s => r (e a b s))
  have j := Z.shared (pole_block t w L _ _) (pole_block t w L _ _) (hit _) (hit _) o (r1 _) (eq L)
  exact large_joint ki c (nz _) j (small _) (lb _ _ (identical _ _)) (lb _ _ (identical _ _)) hi

#print axioms Anchor.poles_sharp

end
end ThreeCubesResearch.HA
