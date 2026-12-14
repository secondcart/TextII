import Game.Topics.Maps

World "Maps"
Level 11
Title "空の定義域からの写像は一つ"

Introduction "定義域が空なら出力の選択肢はありません。Fin.elim0 は Fin 0 の元が存在しないことから任意の型の値を導きます。終域が空の場合も成立します。"

/-- 空の定義域からの写像は一つ。表示された命題を証明してください。 -/
Statement {β : Type*} : ∃! f : Fin 0 → β, True := by
  Hint "空の型からの写像を証人にし、True の証明を与えます。"
  refine ⟨fun i => Fin.elim0 i, True.intro, ?_⟩
  Hint "別の写像 g を取ります。"
  intro g hg
  Hint "写像の等号を入力ごとの等号に変えます。"
  funext i
  Hint "Fin 0 の元は存在しないため、この仮定から任意の目標が従います。"
  exact Fin.elim0 i

Conclusion "空写像が存在することと、写像全体が空集合であることは異なります。"
