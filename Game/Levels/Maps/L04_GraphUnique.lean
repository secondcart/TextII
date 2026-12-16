import Game.Topics.Maps

World "Maps"
Level 4
Title "グラフでは出力がただ一つ存在する"

Introduction "
一意存在 ∃! は証人・条件の成立・証人の一意性を要求します。異なる入力の出力を比較する命題ではありません。
"

/-- グラフでは出力がただ一つ存在する。 -/
Statement {α β : Type*} (f : α → β) (a : α) : ∃! b : β, (a, b) ∈ TextII.graphOf f := by
  Hint (strict := true) "出力の証人として {f} {a} を選び、存在性と一意性を残します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{f} {a}, ?_, ?_⟩`"
  refine ⟨f a, ?_, ?_⟩
  Hint (strict := true) "同じ値の等号です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl
  Hint (strict := true) "別の候補 b と所属の証明を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro b hb`"
  intro b hb
  Hint (strict := true) "目標は `{b} = {f} {a}` です。等号の向きを逆にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hb}.symm`"
  exact hb.symm

Conclusion "
### 証明を振り返る
入力 x を決めると、f x がグラフ上の相手として存在します。ほかの相手も f x に等しいので、出力はちょうど一つです。
"
