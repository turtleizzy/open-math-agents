import Dec30LFLabel

/-! Uniform lift and separation bounds for every admissible partition of the primes. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


open QC.Kit
variable {ι : Type} {κ : ℕ → ι}

variable {k : ℕ} {a' b' x' y' z' : Labels k}


omit [NeZero q] in
theorem retain (h : Bounds C q X) (e : red q Y=red q X) (l : sz Y ≤ sz X) :
    Bounds C q Y := by
  refine ⟨(pow_le_pow_left₀ (sz_nonneg _) l 3).trans h.1,fun v ne d => h.2 v ne ?_⟩
  have a (i : Fin 3) : v i*Y i^2 ≡ v i*X i^2 [ZMOD (q:ℤ)] :=
    ((show Y i ≡ X i [ZMOD (q:ℤ)] from congrFun e i).pow 2).mul_left _
  have t : 3*polar v Y ≡ 3*polar v X [ZMOD (q:ℤ)] :=
    (((a 0).add (a 1)).add (a 2)).mul_left _
  have f : (0:ℤ) ≡ 3*polar v Y [ZMOD (q:ℤ)] := Int.modEq_iff_dvd.mpr (by simpa)
  simpa using (f.trans t).dvd

theorem Blocks.together (a : Blocks n C κ T) (nz : n ≠ 0) :
    ∃ U, Blocks n C κ U ∧ Estimate (72*48^3*loss n C) κ U := by
  obtain ⟨U,f,y⟩ := smaller_row a.row
  refine ⟨U,⟨a.pos,f,fun q h => ?_⟩,?_⟩
  · exact retain (a.bound _ h) (y _ h.pos).1.1 ((y _ h.pos).2 (T q) ⟨rfl,a.row.precise _ h.pos⟩)
  intro D s b p
  have g := Nat.mul_pos b.pos p
  have l := loss_pos nz a.pos
  obtain ⟨Y,h,k⟩ := (a.faces nz b p).lift (a.row.precise _ g) (by positivity) g
  apply (pow_le_pow_left₀ (sz_nonneg _) ((y _ g).2 Y h) 3).trans
  exact k.trans (le_of_eq (by ring))

def Fits (τ : ℕ → Ray k) (κ : ℕ → ι) :=
  ∀ i, ∃ d, ∀ p : ℕ, p.Prime → κ p=i → perp (τ p) d

theorem partitions (h : GoodTarget n) (l : 0 < k) :
    ∃ (τ : ℕ → Ray k) (C K : ℤ), 0 < C ∧ 0 < K ∧
    ∀ {ι : Type} (κ : ℕ → ι), Fits τ κ → ∃ T, Blocks n C κ T ∧ Estimate K κ T := by
  obtain ⟨τ,C,U,c,u⟩ := ray_system h l
  have z := loss_pos h.1 c
  refine ⟨τ,C,72*48^3*loss n C,c,by positivity,?_⟩
  intro ι κ m
  unfold Fits at m
  choose d hd using m
  have pull (i : ι) (q : ℕ) (b : Over {p | κ p=i} q) : Over (Along τ (d i)) q :=
    ⟨b.1,fun p g => ⟨Nat.prime_of_mem_primeFactors g,
      hd i p (Nat.prime_of_mem_primeFactors g) (b.2 p g)⟩⟩
  have R (i : ι) : QC.Kit.Row n {p | κ p=i} (U (d i)) :=
    ⟨fun _ b => (u (d i)).1.1 _ (pull _ _ b),
      fun q _ b t => (u (d i)).1.2 q _ (pull _ _ b) t⟩
  obtain ⟨T,a⟩ := combine (κ:=κ) (fun i => U (d i)) c R
    (fun i q b => (u (d i)).2 q (pull _ _ b))
  exact a.together h.1

#print axioms Blocks.together
#print axioms partitions

end
end ThreeCubesResearch.LF
