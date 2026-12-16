import Game.Topics.Inference
open scoped Classical

World "Inference"
Level 16
Title "場合分けによる存在証明の論理構造"

Introduction "
正の無理数 a と無理数 b で a^b が有理数になる組があるという例では、t=(√2)^√2 が有理数か否かで候補を変えます。この問題はその論理構造だけを抽象化しています。P が真なら u、偽なら v が条件 R を満たします。実数乗の定理そのものはここでは形式化しません。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 場合分けによる存在証明の論理構造。 -/
Statement {α : Type*} (P : Prop) (R : α → Prop) (u v : α)
    (hu : P → R u) (hv : ¬ P → R v) : ∃ x : α, R x := by
  Hint (strict := true) "u と v のどちらを証人にするかは、P の真偽で決められます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint (strict := true) "P が真なら、最初の含意から u が条件を満たすと分かります。u とその証明を組にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{u}, {hu} {hp}⟩`"
  exact ⟨u, hu hp⟩
  Hint (strict := true) "P が偽なら、二つ目の含意が使えます。今度の証人は v です。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{v}, {hv} {hp}⟩`"
  exact ⟨v, hv hp⟩

Conclusion "
### 証明を振り返る
P が真なら u が、P が偽なら v が条件を満たします。どちらの場合にも証人がいるので存在は示せますが、常に同じ証人を選べるとは限りません。
"
