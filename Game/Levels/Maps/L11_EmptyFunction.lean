import Game.Topics.Maps

World "Maps"
Level 11
Title "空の定義域からの写像は一つ"

Introduction "
定義域が空なら出力の選択肢はありません。Fin.elim0 は Fin 0 の元が存在しないことから任意の型の値を導きます。終域が空の場合も成立します。
"

/-- 空の定義域からの写像は一つ。 -/
Statement {β : Type*} : ∃! f : Fin 0 → β, True := by
  Hint (strict := true) "空の型からの写像を証人にし、True の証明を与えます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨fun i => Fin.elim0 i, True.intro, ?_⟩`"
  refine ⟨fun i => Fin.elim0 i, True.intro, ?_⟩
  Hint (strict := true) "別の写像 g を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro g hg`"
  intro g hg
  Hint (strict := true) "写像の等号を入力ごとの等号に変えます。"
  Hint (hidden := true) (strict := true) "入力例　`funext i`"
  funext i
  Hint (strict := true) "Fin 0 の元は存在しないため、この仮定から任意の目標が従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact Fin.elim0 {i}`"
  exact Fin.elim0 i

Conclusion "
### 証明を振り返る
空の定義域には二つの写像の値が食い違う入力がありません。したがってどの二写像も各点で一致し、写像として等しくなります。
"
