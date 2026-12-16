import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 4
Title "空の添字集合なら選択関数は存在する"

Introduction "空集合が族の中にある場合と、族自体が空の場合は異なります。後者では選択する添字が一つもありません。"

/-- 空の添字集合なら選択関数は存在する。 -/
Statement {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  Hint "空の型からの写像を証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨fun i => Empty.elim i, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨fun i => Empty.elim i, ?_⟩
  Hint "任意の添字について選択条件を証明します。"
  Hint (hidden := true) "入力例：`intro i`。変数名は画面に合わせてください。"
  intro i
  Hint "添字そのものが存在しないので任意の結論が従います。"
  Hint (hidden := true) "入力例：`exact Empty.elim i`。変数名は画面に合わせてください。"
  exact Empty.elim i

NewTheorem TextII.noChoiceWithEmpty

Conclusion "空の添字集合なら選択関数は存在するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 空の型からの写像を証人に選びます。 Lean：`refine ⟨fun i => Empty.elim i, ?_⟩`\n2. 仮定を置くか、任意の対象を固定する。 任意の添字について選択条件を証明します。 Lean：`intro i`\n3. 得られた証明を現在の結論に適用する。 添字そのものが存在しないので任意の結論が従います。 Lean：`exact Empty.elim i`"
