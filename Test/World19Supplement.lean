import Game.Topics.CountableSets

open Set

namespace TextII.World19Supplement

-- 第17問。偶数番号と奇数番号を別々に読み戻します。
def unrank (n : ℕ) : ℤ :=
  if n % 2 = 0 then -((n / 2 : ℕ) : ℤ) else ((n / 2 : ℕ) : ℤ) + 1

theorem rank_unrank (n : ℕ) : intRank (unrank n) = n := by
  unfold unrank
  split
  · exact intRankEven n (by assumption)
  · exact intRankOdd n (by assumption)

theorem unrank_rank (z : ℤ) : unrank (intRank z) = z := by
  apply intRankInj
  exact rank_unrank _

#eval ([-3, -2, -1, 0, 1, 2, 3] : List ℤ).map (fun z => (z, intRank z, intCode z))
#eval (List.range 7).map unrank

-- 第20問。通常の Lean で帰納法を直接使う場合です。
example (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact TextII.triTwiceStep n ih

-- 第30問。各対角線では左上から右下へ、第一成分を 1 ずつ増やします。
def line (s : ℕ) : List (ℕ × ℕ) :=
  (List.range (s + 1)).map (fun a => (a, s - a))

#eval (List.range 5).map line
example : ((List.range 5).flatMap line).map diagCode = List.range 15 := by rfl
example : diagCode (5, 0) = 20 := by rfl
example (p : ℕ × ℕ) (h : diagCode p = 20) : p = (5, 0) := diagInj h

-- 第56問。共通の逆の式を直接使えば、各行で分子の列挙を選ぶ手順を省けます。
def direct (p : PosNat × ℕ) : ℚ := (unrank p.2 : ℚ) / (p.1.val : ℚ)

theorem directSurj : Function.Surjective direct := by
  intro r
  refine ⟨(⟨r.den, r.den_pos⟩, intRank r.num), ?_⟩
  change (unrank (intRank r.num) : ℚ) / (r.den : ℚ) = r
  rw [unrank_rank]
  exact Rat.num_div_den r

-- 数学の議論での行ごとの選択と、Lean が参照する定義の公理依存を分けて見ます。
#print axioms unrank_rank
#print axioms TextII.intEquiv
#print axioms TextII.diagSame
#print axioms TextII.firstIndex
#print axioms TextII.firstIndexInj
#print axioms TextII.countableUnion
#print axioms TextII.rationalsByDenominator
#print axioms TextII.commonEnumerationSurj
#print axioms directSurj

end TextII.World19Supplement
