import Game.Topics.CantorTheorem

open Set

universe cantorU
open scoped Classical

World "CantorTheorem"
Level 30
Title "単射で符号化した集合を復元できる"

Introduction "
単射なら符号 i S から元の集合 S が復元できます。Classical.choose は原像の存在証明から証人を選びます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 単射で符号化した集合を復元できる。 -/
Statement {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  Hint (strict := true) "{i} {S} の原像として {S} 自身を選べます。"
  Hint (hidden := true) (strict := true) "入力例　`have hex : ∃ T : Set {α}, {i} T = {i} {S} := ⟨{S}, rfl⟩`"
  have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩
  Hint (strict := true) "復号写像の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.cantorDecode`"
  unfold TextII.cantorDecode
  Hint (strict := true) "原像が存在する側の分岐を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [dite_eq_left {hex}]`"
  rw [dite_eq_left hex]
  Hint (strict := true) "単射性を使って、集合の等号を符号の等号に帰着させます。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hi}`"
  apply hi
  Hint (strict := true) "選択された原像は条件を満たします。"
  Hint (hidden := true) (strict := true) "入力例　`exact Classical.choose_spec {hex}`"
  exact Classical.choose_spec hex

Conclusion "
### 証明を振り返る
ある集合に割り当てた符号には、その集合が原像として存在します。符号化が単射ならほかに原像がないので、復号結果は必ず元の集合です。
"
