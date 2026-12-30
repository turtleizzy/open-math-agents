import Dec30QCSolidReserve
import Dec30QCSolidFamily
import Dec26GridHeight

/-! The finite list of possible twists and the collision exclusion on its parameter line. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid

def Pool (n M : ℤ) (q : Eis) : Prop :=
  ∃ (q₀ : Eis) (R : Vec Eis) (t : ℤ),
    let d := q₀.norm
    let k := d*(M*d)
    0 < d ∧ d ≤ twistBound n ∧ Box k R ∧ 0 ≤ t ∧ t < |(form n R).det| ∧
      (d:Eis)^3*q=(form n R).val (k*t)*q₀

theorem guarding {g : Form} {q : ℤ → Eis} {m d t : ℤ} (h₆ : 6 ∣ m) (hd : d ∣ m)
    (hf : ∀ p : ℕ, p.Prime → ¬(p:ℤ) ∣ d*m →
      ¬((p:ℤ)^2 ∣ (g.val (d*m*t)).norm ∧ (p:ℤ)^2 ∣ (g.val (d*m*(t+p))).norm))
    (ha : Avoid m (q 0).norm)
    (hn : ∀ i : ℤ, d^5*(q i).norm=(g.val (d*m*(t+i))).norm) :
    ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (q 0).norm →
    ¬(p:ℤ) ∣ 6 ∧ ¬((p:ℤ)^2 ∣ (q 0).norm ∧ (p:ℤ)^2 ∣ (q p).norm) := by
  intro p hp u
  have hm : ¬(p:ℤ) ∣ m := fun e => ha p hp e u
  have h : ¬(p:ℤ) ∣ d*m :=
    fun e => hm (((prime hp).dvd_mul.mp e).elim (fun v => v.trans hd) id)
  refine ⟨fun e => hm (e.trans h₆),?_⟩
  rintro ⟨a,b⟩
  have r := hn 0
  rw [add_zero] at r
  apply hf p hp h
  rw [←r,←hn]
  exact ⟨dvd_mul_of_dvd_right a _,dvd_mul_of_dvd_right b _⟩

theorem pool_line {n M x y z k : ℤ} {q₀ : Eis} {P : Vec Eis}
    (hn : ¬∃ i : ℤ, i^3=n) (he : x^3+y^3+z^3=n)
    (hs : ¬3 ∣ y+z) (h : Primitive x y z)
    (hm : 0 < M) (hm₁ : 30 ∣ M) (hb : beta y z ≠ 0)
    (u : 0 < q₀.norm) (v : q₀.norm ≤ twistBound n)
    (hP : beta y z ∣ ev (x:Eis) P) (eqP : N (n:Eis) P=q₀*beta y z) :
    ∃ (a b : Vec Eis) (q : ℤ → Eis), Pool n M (q 0) ∧ IsCoprime M (q 0).norm ∧
      (∀ i : ℤ, Shape (shift a i b) k) ∧
      (∀ i : ℤ, N (n:Eis) (shift a i b)=q i*beta y z) ∧
      (∀ i : ℤ, beta y z ∣ ev (x:Eis) (shift a i b)) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (q 0).norm →
        ¬(p:ℤ) ∣ 6 ∧ ¬((p:ℤ)^2 ∣ (q 0).norm ∧ (p:ℤ)^2 ∣ (q p).norm) := by
  let d := q₀.norm
  let m := M*d
  have mp : 0 < m := mul_pos hm u
  have mv : 30 ∣ m := dvd_mul_of_dvd_left hm₁ _
  have m3 : 3 ∣ m := (show (3:ℤ) ∣ 30 by decide).trans mv
  have m6 : 6 ∣ m := (show (6:ℤ) ∣ 30 by decide).trans mv
  obtain ⟨B,q₁,h₁,h₂,h₃,h₄⟩ := start h he hs k mp.ne' m3
  have hz : beta y z ∣ (n:Eis)-(x:Eis)^3 :=
    ⟨((y+z:ℤ):Eis)*star (beta y z),by linear_combination -base he⟩
  obtain ⟨U,hU⟩ := index hb hz hP h₂ eqP
  obtain ⟨V,hV,hg⟩ := reserve hn (mul_pos u mp) U
  obtain ⟨t,ht,hu,hf⟩ := Form.select hg (dvd_mul_of_dvd_right mv _)
  choose q H H' N₁ A using fun i : ℤ => family_data V (t+i) hz hP h₂ h₃ h₁ m3 h₄
  have a := N₁ 0
  rw [add_zero] at a
  have co : Avoid M (q 0).norm :=
    fun p hp e => A 0 p hp (dvd_mul_of_dvd_left e _)
  refine ⟨family n m B P V t,sc (m:Eis) P,q,
    ⟨q₀,_,t,u,v,hV,ht,hu,exact_line hb eqP hU a⟩,co.coprime,?_,?_,?_,
    guarding m6 (dvd_mul_left _ _) hf (A 0) (fun i => norm_line hb u rfl eqP hU (N₁ i))⟩
  · exact fun i => (line n m B P V t i).symm ▸ H i
  · exact fun i => (line n m B P V t i).symm ▸ N₁ i
  · exact fun i => (line n m B P V t i).symm ▸ H' i

#print axioms pool_line

end Flag.Solid

end ThreeCubesResearch.QC
