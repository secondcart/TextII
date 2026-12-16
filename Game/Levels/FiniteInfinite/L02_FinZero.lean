import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 2
Title "Fin 0 に元は存在しない"

Introduction "
Nonempty は対象が少なくとも一つ存在するという命題です。Fin 0 の元が存在すると矛盾します。
"

/-- Fin 0 に元は存在しない。 -/
Statement : ¬ Nonempty (Fin 0) := by
  Hint (strict := true) "元が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "存在する元 i を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨i⟩`"
  rcases h with ⟨i⟩
  Hint (strict := true) "{i} の範囲条件を取り出します。途中で使う `↑{i} < 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hi : {i}.val < 0 := {i}.isLt`"
  have hi : i.val < 0 := i.isLt
  Hint (strict := true) "自然数が0未満になることはありません。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

Conclusion "
### 証明を振り返る
Fin 0 に元があれば、その値は 0 未満の自然数になります。そのような自然数はないので、Fin 0 には元がありません。
"
