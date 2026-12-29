import Dec29BlockThin
import Dec29BlockRecover

/-! Recovery at one fixed exponential allowance on a single prescribed chain of moduli. -/
namespace ThreeCubesResearch.Block

open Stride (Vec Path Width Bits Rate cube)

def Coherent (T : ℕ → Vec) : Prop :=
  ∀ j i, (modulus j:ℤ) ∣ T (j+1) i-T j i
def Double (T : ℕ → Vec) (n : ℤ) : Prop :=
  ∃ J, ∀ j ≥ J, (modulus j:ℤ)^2 ∣ cube (T j)-n

variable {s : Path} {T : ℕ → Vec} {n : ℤ}

theorem Thin.accurate (g : Thin s.T) (m : ∀ j, s.q j=(modulus j:ℤ)) (d : Double s.T n) :
    ∃ J, Accurate s n J := by
  obtain ⟨K,b⟩ := g.steps m
  obtain ⟨M,t⟩ := d
  let J := max K M
  have h (j : ℕ) (l : J≤ j) : s.q j^2∣cube (s.T j)-n := by
    rw [m];exact t j (le_trans (le_max_right _ _) l)
  have e (j : ℕ) : (2:ℤ)^j ∣ s.q j := by rw [m];exact_mod_cast dyadic j
  have o (j : ℕ) (l : J≤ j) : K≤ j := le_trans (le_max_left _ _) l
  refine ⟨J,⟨by decide,?_,?_,?_,?_,?_⟩,fun j l => (b j (o j l)).1,h,?_⟩
  · intro j _
    rw [m]
    exact_mod_cast (modulus_pos _).ne'
  · intro j _
    rw [m,m,next]
    exact Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)
  · intro j _
    simpa using e j
  · intro j l
    simp only [Nat.cast_ofNat,Nat.div_one]
    exact (mul_dvd_mul_left _ (e j)).trans (by rw [←sq];exact h j l)
  · intro j l
    simpa using (b j (o j l)).2
  intro p hp R
  obtain ⟨j,lj,k,w,u⟩ := frequent p hp R
  exact ⟨j,lj,k,w,by rw [m];exact_mod_cast u⟩

theorem recover (c : Coherent T) (b : Thin T) (d : Double T n) : XS.Represented n := by
  unfold Coherent at c
  choose v hv using c
  have step (j : ℕ) : T (j+1)=T j+(modulus j:ℤ) • v j := by
    ext i
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_eq_iff_eq_add'.mp (hv j i)
  let s : Path := ⟨T,v,fun j => modulus j,step⟩
  obtain ⟨J,w⟩ := Thin.accurate (s:=s) b (fun _ => rfl) d
  exact w.recover

theorem criterion (n : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔
    ∃ T : ℕ → Vec, Coherent T ∧ Thin T ∧ Double T n := by
  constructor
  · rintro ⟨x,y,z,e⟩
    let u : Vec := ![x,y,z]
    refine ⟨fun _ => u,fun j i => by simp,?_,0,fun j _ => by simp [u,cube,e]⟩
    obtain ⟨L,h⟩ := width_exists u
    refine ⟨L,?_⟩
    intro j l i
    have k : (2:ℤ)^j ≤ modulus j := by exact_mod_cast Nat.le_of_dvd (modulus_pos j) (dyadic j)
    exact le_trans ((h i).mono l) (k.trans (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ (by decide))))
  rintro ⟨T,c,b,d⟩
  exact recover c b d

#print axioms Thin.accurate
#print axioms recover
#print axioms criterion

end ThreeCubesResearch.Block
