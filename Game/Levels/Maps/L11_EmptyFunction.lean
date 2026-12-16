import Game.Topics.Maps

World "Maps"
Level 11
Title "空の定義域からの写像は一つ"

Introduction "定義域が空なら出力の選択肢はありません。Fin.elim0 は Fin 0 の元が存在しないことから任意の型の値を導きます。終域が空の場合も成立します。"

/-- 空の定義域からの写像は一つ。表示された命題を証明してください。 -/
Statement {β : Type*} : ∃! f : Fin 0 → β, True := by
  Hint "空の型からの写像を証人にし、True の証明を与えます。"
  Hint (hidden := true) "入力例：`refine ⟨fun i => Fin.elim0 i, True.intro, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨fun i => Fin.elim0 i, True.intro, ?_⟩
  Hint "別の写像 g を取ります。"
  Hint (hidden := true) "入力例：`intro g hg`。変数名は画面に合わせてください。"
  intro g hg
  Hint "写像の等号を入力ごとの等号に変えます。"
  Hint (hidden := true) "入力例：`funext i`。変数名は画面に合わせてください。"
  funext i
  Hint "Fin 0 の元は存在しないため、この仮定から任意の目標が従います。"
  Hint (hidden := true) "入力例：`exact Fin.elim0 i`。変数名は画面に合わせてください。"
  exact Fin.elim0 i

Conclusion "空写像が存在することと、写像全体が空集合であることは異なります。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 空の型からの写像を証人にし、True の証明を与えます。 Lean：`refine ⟨fun i => Fin.elim0 i, True.intro, ?_⟩`\n2. 仮定を置くか、任意の対象を固定する。 別の写像 g を取ります。 Lean：`intro g hg`\n3. 任意の入力での値の一致を示す。 写像の等号を入力ごとの等号に変えます。 Lean：`funext i`\n4. 得られた証明を現在の結論に適用する。 Fin 0 の元は存在しないため、この仮定から任意の目標が従います。 Lean：`exact Fin.elim0 i`"
