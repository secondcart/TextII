import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 34
Title "選択の原理：非空型の族から同時に選ぶ"

Introduction "添字ごとに型 B i が変わることを許した関数を作ります。chooseOne は Lean 自身の Classical.choice を使用します。ZFC の選択公理を直接証明したわけではありません。"

/-- 選択の原理：非空型の族から同時に選ぶ。 -/
Statement {ι : Type*} (B : ι → Type*) (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  Hint "依存する関数そのものを証人として構成します。"
  Hint (hidden := true) "入力例：`refine ⟨?_⟩`。変数名は画面に合わせてください。"
  refine ⟨?_⟩
  Hint "任意の添字 i に対応する型の元を作ります。"
  Hint (hidden := true) "入力例：`intro i`。変数名は画面に合わせてください。"
  intro i
  Hint "各型の非空性を選択の原理に渡します。"
  Hint (hidden := true) "入力例：`exact TextII.chooseOne (h i)`。変数名は画面に合わせてください。"
  exact TextII.chooseOne (h i)


Conclusion "選択の原理：非空型の族から同時に選ぶを証明できました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 依存する関数そのものを証人として構成します。 Lean：`refine ⟨?_⟩`\n2. 仮定を置くか、任意の対象を固定する。 任意の添字 i に対応する型の元を作ります。 Lean：`intro i`\n3. 得られた証明を現在の結論に適用する。 各型の非空性を選択の原理に渡します。 Lean：`exact TextII.chooseOne (h i)`"
