import Dec30LFSeven

/-! Every ternary coloring has a difference set containing a hyperplane. -/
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

attribute [local instance] sevenPrime

theorem three_turn (x v : Labels k) : x-(x+v+v)=v := by
  funext i
  exact (show ∀ s t : Fin 3, s-(s+t+t)=t by decide) (x i) (v i)

theorem rainbow_zero :
    ∀ a b c : Fin 3, a≠b → b≠c → c≠a → root7 a+root7 b+root7 c=0 := by decide

theorem rainbow {f : Labels k → Fin 3} {y d : Labels k} (h : coeff7 f y ≠ 0)
    (w : prod3 y d = 0) : ∃ a b, f a=f b ∧ a-b=d := by
  by_contra z
  have t (x y : Labels k) (e : x-y=d) : f x≠f y := fun u => z ⟨x,y,u,e⟩
  let g (x : Labels k) := root7 (prod3 y x)*root7 (f x)
  have a (x : Labels k) : g x + g (x+d) + g (x+d+d)=0 := by
    have v := rainbow_zero _ _ _ (t (x+d) x (add_sub_cancel_left _ _))
      (t x (x+d+d) (three_turn _ _)) (t (x+d+d) (x+d) (add_sub_cancel_left _ _))
    have shift (u : Labels k) : prod3 y (u+d)=prod3 y u := by
      rw [prod3_comm,prod3_add,prod3_comm d,w,add_zero,prod3_comm]
    dsimp [g]
    rw [shift,shift,shift,←mul_add,←mul_add,add_comm (root7 (f x)),v,mul_zero]
  have b := Equiv.sum_comp (Equiv.addRight d) g
  have c := Equiv.sum_comp (Equiv.addRight (d+d)) g
  change (∑ x : Labels k, g (x+d)) = _ at b
  change (∑ x : Labels k, g (x+(d+d))) = _ at c
  have e : (3:ZMod 7) * coeff7 f y = 0 := by
    change 3*(∑ x, g x)=0
    rw [show (3:ZMod 7)*(∑ x, g x)=(∑ x, g x)+(∑ x, g (x+d))+(∑ x, g (x+(d+d))) by
      rw [b,c];ring,←sum_add_distrib,←sum_add_distrib]
    exact sum_eq_zero fun x _ => by rw [←add_assoc x];exact a x
  exact mul_ne_zero (by decide) h e

theorem plane (f : Labels k → Fin 3) (p : 0 < k) :
    ∃ y : Ray k, ∀ d, prod3 y.val d=0 → ∃ a b, f a=f b ∧ a-b=d := by
  obtain ⟨y,h⟩ := live7 f
  have sub (u : Labels k) (d : Labels k) : prod3 (-u) d = - prod3 u d := by
    simp [prod3,neg_mul]
  by_cases ne : y=0
  · let e : Labels k := fun _ => 1
    have b : e≠0 := fun he => (by decide : (1:Fin 3) ≠ 0) (congrFun he ⟨0,p⟩)
    have ex : Nonempty (Ray k) := (direction b).elim (fun u => ⟨⟨_,u⟩⟩) (fun u => ⟨⟨_,u⟩⟩)
    exact ⟨ex.some,fun _ _ => rainbow h (by simp [ne,prod3])⟩
  rcases direction ne with u|u
  · exact ⟨⟨_,u⟩,fun _ a => rainbow h (by simpa using a)⟩
  exact ⟨⟨_,u⟩,fun _ a => rainbow h (by simpa [sub] using a)⟩

#print axioms plane

end
end ThreeCubesResearch.LF
