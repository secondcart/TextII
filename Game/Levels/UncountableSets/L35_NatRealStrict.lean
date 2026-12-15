import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 35
Title "自然数の濃度は実数の濃度より真に小さい"

Introduction "自然数の濃度は実数の濃度より真に小さい。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 自然数の濃度は実数の濃度より真に小さい。 -/
Statement : TextII.SizeLT ℕ ℝ := by
  Hint "SizeLT は単射の存在と全単射の不存在の連言です。"
  constructor
  Hint "自然数から実数への単射を利用します。"
  exact TextII.sizeLEOfInj (fun n : ℕ => (n : ℝ)) TextII.natRealInj
  Hint "全単射が存在すると仮定します。"
  intro h
  Hint "全単射を取り出します。"
  rcases h with ⟨e⟩
  Hint "逆向きの単射が存在すれば実数は可算になり矛盾します。"
  exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)

NewTheorem TextII.realsNotCountable TextII.natRealInj TextII.natRealStrict

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
