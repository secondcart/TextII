import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 34
Title "定数列はCauchy列"

Introduction "
Cauchy 列では、十分先の任意の二項の距離をいくらでも小さくできます。二列の同値性では、同じ番号の二項を比較します。二つの誤差を足すときは先に許容幅を分けておきます。

式を整理して `0 < ε` という形で考えてみましょう。
"

/-- 定数列はCauchy列。 -/
Statement (a : ℚ) : TextII.RatCauchy (fun _ => a) := by
  Hint (strict := true) "任意の正の有理数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint (strict := true) "添字0で十分です。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint (strict := true) "十分先の二項を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro m n hm hn`"
  intro m n hm hn
  Hint (strict := true) "同じ数の差と0の絶対値を簡約します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [sub_self, abs_zero]`"
  simp only [sub_self, abs_zero]
  Hint (strict := true) "正の誤差という仮定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hε}`"
  exact hε

NewDefinition TextII.RatCauchy
NewTheorem TextII.ratMulHalf abs_zero sub_self

Conclusion "
### 証明を振り返る
定数列ではどの二項を取っても差が 0 です。どの正の誤差に対しても最初から条件を満たすため、定数列は Cauchy 列です。
"
