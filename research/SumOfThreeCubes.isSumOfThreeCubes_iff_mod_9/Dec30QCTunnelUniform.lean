import Dec30QCTunnelSharp

/-! The multiplier and starting smooth factor work for all inputs to the three-prime test. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor
attribute [local instance] Rotor.threeSize

variable {P : Base} {J H S m : ℕ} {r s t : ℤ}


structure Uniform (P : Base) (C : ℤ) (S H J m : ℕ) : Prop where
  pm : 0 < m
  pj : 0 < J
  prime : ∀ B, Free P B → B.Coprime J
  run : ∀ {X : ℕ} {w z : ℤ}, Input P C X w z → Free P (X^4) → J ≤ X →
    ∃ t : ℤ, (X:ℤ)^4 ∣ m*w-t ∧ Heads P S H J X t

theorem uniform (P : Base) (c : 0 ≤ C) (cap : ∀ i, P.p i ≤ S)
    (big : 2*S^2 ≤ H) : ∃ J m, Uniform P C S H J m := by
  have ps := (P.prime 0).pos.trans_le (cap 0)
  have ph : 0 < H := lt_of_lt_of_le (by positivity) big
  obtain ⟨m,hm,N,hn⟩ := Input.small P C S H c ps ph
  let u : V := fun _ => N
  let J := P.prod u
  refine ⟨J,m,hm,P.prod_pos u,fun _ f => f.prod u,?_⟩
  intro X w z f fr large
  have px := (P.prod_pos u).trans_le large
  apply Sharp.ends _ cap big (P.prod_pos u) large
  intro v lo hi
  have e : P.prod (u+v) = J*P.prod v := P.prod_add _ _
  rw [← e] at lo hi ⊢
  exact ⟨fr.prod _,hn f fr px (u+v) (fun i => Nat.le_add_right _ _) lo hi⟩

theorem smooth_free (pa : Free P p) (qa : Free P q) (mx : Smooth p q X) : Free P X := by
  obtain ⟨i,j,rfl⟩ := mx
  exact fun l => ((pa l).pow_right i).mul_right ((qa l).pow_right j)

theorem free_at (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A) (hp : p.Prime)
    (np : ¬MeshSharp.AtPrime F p D A) : Free P p :=
  fun i => (Nat.coprime_primes (P.prime i) hp).mpr (fun e => np (e ▸ cp i))

#print axioms uniform
#print axioms free_at

end
end Tunnel

end ThreeCubesResearch.QC
