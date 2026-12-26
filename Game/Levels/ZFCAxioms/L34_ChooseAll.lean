import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 34
Title "添字ごとに異なる型から同時に選ぶ"

Introduction "
第33問で出力先を一つの型に固定した条件を外します。添字 `i` によって型 `B i` が変わると、同じ値を返す方法をそのまま使えるでしょうか。

`(i : ι) → B i` は、各 `i` でその型に合う値を返す関数の型です。
"

/-- 添字ごとに異なる型から同時に選ぶ。 -/
Statement {ι : Type*} (B : ι → Type*) (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  Hint "各型の非空性はすでにあります。残るのは、すべての添字で働く関数を一つ作ることです。"
  Hint (hidden := true) "入力例　`refine ⟨?_⟩`"
  refine ⟨?_⟩
  Hint "添字を一つ受け取ると、必要な出力の型は何になりますか。"
  Hint (hidden := true) "入力例　`intro i`"
  intro i
  Hint "`{h}` をいまの添字に適用し、その非空性を第33問の選択操作に渡します。"
  Hint (hidden := true) "入力例　`exact TextII.chooseOne ({h} {i})`"
  exact TextII.chooseOne (h i)

NewTheorem TextII.chooseAll
DisabledTheorem TextII.chooseAll

Conclusion "
### 証明を振り返る
どの `i` でも `h i` は `B i` に元があることを保証します。`TextII.chooseOne (h i)` でその元を選び、全添字にわたる一つの関数を作りました。型ごとの非空性から一斉の選び方を得るところで `Classical.choice` を使っています。
"
