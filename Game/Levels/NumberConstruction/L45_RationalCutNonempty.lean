import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 45
Title "有理数の切断：非空"

Introduction "
同じ実数を表す列をまとめる方法に続いて、その数より小さい有理数を集める方法を考えます。有理数 r を境にした集合の中に、必ず元を見つけられますか。

`TextII.rationalCut r` は `q < r` を満たす有理数 q の集合です。第45〜48問で Dedekind 切断の四条件を一つずつ調べます。
"

/-- 有理数の切断：非空。 -/
Statement (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  Hint "どんな r に対しても確実に小さくなる有理数を一つ、r を使って表せますか。"
  Hint (hidden := true) "入力例　`refine ⟨{r} - 1, ?_⟩`"
  refine ⟨r - 1, ?_⟩
  Hint "選んだ元の所属を、端点との厳密な不等式に直します。"
  Hint (hidden := true) "入力例　`change {r} - 1 < {r}`"
  change r - 1 < r
  Hint "両辺の差が正になることを線形算術で確かめます。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewDefinition TextII.rationalCut
NewTheorem TextII.constNotRel

Conclusion "
### 紙の証明
例えば r − 1 は有理数で、r − 1 < r です。したがって r より小さい有理数の集合は空ではありません。
"
