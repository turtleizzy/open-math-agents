import ResidualCertificates
import ResidualSieve
import Mathlib.Tactic.IntervalCases

/-! The cube-free cofactor and scale bounds below are proved by Lean kernel
reduction, including its own generation of the continued fraction witnesses. -/

namespace ThreeCubesResearch.CheckedResidualWindow
open ResidualCertificates ResidualWindow ResidualSieve

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def limit : ℕ := 10^100

private def segment (i : ℕ) :=
  (List.range 10).all fun j =>
    let m := 10*i+j+1
    !(possible m) || valid limit (makeRow limit m)

private theorem case0 : segment 0=true := by decide +kernel
private theorem case1 : segment 1=true := by decide +kernel
private theorem case2 : segment 2=true := by decide +kernel
private theorem case3 : segment 3=true := by decide +kernel
private theorem case4 : segment 4=true := by decide +kernel
private theorem case5 : segment 5=true := by decide +kernel
private theorem case6 : segment 6=true := by decide +kernel
private theorem case7 : segment 7=true := by decide +kernel
private theorem case8 : segment 8=true := by decide +kernel
private theorem case9 : segment 9=true := by decide +kernel
private theorem case10 : segment 10=true := by decide +kernel
private theorem case11 : segment 11=true := by decide +kernel
private theorem case12 : segment 12=true := by decide +kernel
private theorem case13 : segment 13=true := by decide +kernel
private theorem case14 : segment 14=true := by decide +kernel
private theorem case15 : segment 15=true := by decide +kernel
private theorem case16 : segment 16=true := by decide +kernel
private theorem case17 : segment 17=true := by decide +kernel
private theorem case18 : segment 18=true := by decide +kernel
private theorem case19 : segment 19=true := by decide +kernel
private theorem case20 : segment 20=true := by decide +kernel
private theorem case21 : segment 21=true := by decide +kernel
private theorem case22 : segment 22=true := by decide +kernel
private theorem case23 : segment 23=true := by decide +kernel
private theorem case24 : segment 24=true := by decide +kernel
private theorem case25 : segment 25=true := by decide +kernel
private theorem case26 : segment 26=true := by decide +kernel
private theorem case27 : segment 27=true := by decide +kernel
private theorem case28 : segment 28=true := by decide +kernel
private theorem case29 : segment 29=true := by decide +kernel
private theorem case30 : segment 30=true := by decide +kernel
private theorem case31 : segment 31=true := by decide +kernel
private theorem case32 : segment 32=true := by decide +kernel
private theorem case33 : segment 33=true := by decide +kernel
private theorem case34 : segment 34=true := by decide +kernel
private theorem case35 : segment 35=true := by decide +kernel
private theorem case36 : segment 36=true := by decide +kernel
private theorem case37 : segment 37=true := by decide +kernel
private theorem case38 : segment 38=true := by decide +kernel
private theorem case39 : segment 39=true := by decide +kernel
private theorem case40 : segment 40=true := by decide +kernel
private theorem case41 : segment 41=true := by decide +kernel
private theorem case42 : segment 42=true := by decide +kernel
private theorem case43 : segment 43=true := by decide +kernel
private theorem case44 : segment 44=true := by decide +kernel
private theorem case45 : segment 45=true := by decide +kernel
private theorem case46 : segment 46=true := by decide +kernel
private theorem case47 : segment 47=true := by decide +kernel
private theorem case48 : segment 48=true := by decide +kernel
private theorem case49 : segment 49=true := by decide +kernel
private theorem case50 : segment 50=true := by decide +kernel
private theorem case51 : segment 51=true := by decide +kernel
private theorem case52 : segment 52=true := by decide +kernel
private theorem case53 : segment 53=true := by decide +kernel
private theorem case54 : segment 54=true := by decide +kernel
private theorem case55 : segment 55=true := by decide +kernel
private theorem case56 : segment 56=true := by decide +kernel
private theorem case57 : segment 57=true := by decide +kernel
private theorem case58 : segment 58=true := by decide +kernel
private theorem case59 : segment 59=true := by decide +kernel
private theorem case60 : segment 60=true := by decide +kernel
private theorem case61 : segment 61=true := by decide +kernel
private theorem case62 : segment 62=true := by decide +kernel
private theorem case63 : segment 63=true := by decide +kernel
private theorem case64 : segment 64=true := by decide +kernel
private theorem case65 : segment 65=true := by decide +kernel
private theorem case66 : segment 66=true := by decide +kernel
private theorem case67 : segment 67=true := by decide +kernel
private theorem case68 : segment 68=true := by decide +kernel
private theorem case69 : segment 69=true := by decide +kernel
private theorem case70 : segment 70=true := by decide +kernel
private theorem case71 : segment 71=true := by decide +kernel
private theorem case72 : segment 72=true := by decide +kernel
private theorem case73 : segment 73=true := by decide +kernel
private theorem case74 : segment 74=true := by decide +kernel
private theorem case75 : segment 75=true := by decide +kernel
private theorem case76 : segment 76=true := by decide +kernel
private theorem case77 : segment 77=true := by decide +kernel
private theorem case78 : segment 78=true := by decide +kernel
private theorem case79 : segment 79=true := by decide +kernel
private theorem case80 : segment 80=true := by decide +kernel
private theorem case81 : segment 81=true := by decide +kernel
private theorem case82 : segment 82=true := by decide +kernel
private theorem case83 : segment 83=true := by decide +kernel
private theorem case84 : segment 84=true := by decide +kernel
private theorem case85 : segment 85=true := by decide +kernel
private theorem case86 : segment 86=true := by decide +kernel
private theorem case87 : segment 87=true := by decide +kernel
private theorem case88 : segment 88=true := by decide +kernel
private theorem case89 : segment 89=true := by decide +kernel
private theorem case90 : segment 90=true := by decide +kernel
private theorem case91 : segment 91=true := by decide +kernel
private theorem case92 : segment 92=true := by decide +kernel
private theorem case93 : segment 93=true := by decide +kernel
private theorem case94 : segment 94=true := by decide +kernel
private theorem case95 : segment 95=true := by decide +kernel
private theorem case96 : segment 96=true := by decide +kernel
private theorem case97 : segment 97=true := by decide +kernel
private theorem case98 : segment 98=true := by decide +kernel
private theorem case99 : segment 99=true := by decide +kernel

private theorem all_sets {i : ℕ} (hi : i<100) : segment i=true := by
  interval_cases i
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19
  · exact case20
  · exact case21
  · exact case22
  · exact case23
  · exact case24
  · exact case25
  · exact case26
  · exact case27
  · exact case28
  · exact case29
  · exact case30
  · exact case31
  · exact case32
  · exact case33
  · exact case34
  · exact case35
  · exact case36
  · exact case37
  · exact case38
  · exact case39
  · exact case40
  · exact case41
  · exact case42
  · exact case43
  · exact case44
  · exact case45
  · exact case46
  · exact case47
  · exact case48
  · exact case49
  · exact case50
  · exact case51
  · exact case52
  · exact case53
  · exact case54
  · exact case55
  · exact case56
  · exact case57
  · exact case58
  · exact case59
  · exact case60
  · exact case61
  · exact case62
  · exact case63
  · exact case64
  · exact case65
  · exact case66
  · exact case67
  · exact case68
  · exact case69
  · exact case70
  · exact case71
  · exact case72
  · exact case73
  · exact case74
  · exact case75
  · exact case76
  · exact case77
  · exact case78
  · exact case79
  · exact case80
  · exact case81
  · exact case82
  · exact case83
  · exact case84
  · exact case85
  · exact case86
  · exact case87
  · exact case88
  · exact case89
  · exact case90
  · exact case91
  · exact case92
  · exact case93
  · exact case94
  · exact case95
  · exact case96
  · exact case97
  · exact case98
  · exact case99

theorem no_representation {m : ℕ} {z u x y : ℤ} (hm : 0<m) (hm' : m≤1000)
    (eqn : z^3+(m:ℤ)*u^3=114) (hu : |u|≤(10:ℤ)^100) : x^3+y^3+z^3≠114 := by
  let i := (m-1)/10
  let j := (m-1)%10
  have ij : 10*i+j+1=m := by dsimp [i,j]; omega
  have hi : i<100 := by dsimp [i]; omega
  have hj : j∈List.range 10 := List.mem_range.mpr (by dsimp [j]; omega)
  have h := List.all_eq_true.mp (all_sets hi) j hj
  have hp := necessary eqn
  change (!(possible (10*i+j+1)) || valid limit (makeRow limit (10*i+j+1)))=true at h
  rw [ij,hp] at h
  have ord : |u|≤(limit:ℤ) := by simpa [limit] using hu
  exact row_sound limit (makeRow limit m) (by simpa using h) eqn ord x y

end ThreeCubesResearch.CheckedResidualWindow
