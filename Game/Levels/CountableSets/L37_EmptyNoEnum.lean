import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 37
Title "空集合には自然数からの写像がない"

Introduction "
同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 空集合には自然数からの写像がない。 -/
Statement : ¬ Nonempty (ℕ → Fin 0) := by
  Hint (strict := true) "写像が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "写像を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "0の出力は存在しない型の元になり矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Fin.elim0 ({e} 0)`"
  exact Fin.elim0 (e 0)

NewTheorem TextII.countableIffEnumeration

Conclusion "
### 証明を振り返る
自然数から空集合へ写像があると、0 に対する出力が空集合の元になります。これが列挙による特徴付けに非空性が要る理由です。
"
