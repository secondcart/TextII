import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 33
Title "選択の原理：非空型から定数関数を作る"

Introduction "chooseOne h は Classical.choice h を包んだ学習用の定義です。今回は β から選んだ元をすべての入力に返す定数関数を構成します。この単純な非空性の命題は存在の分解によっても証明できます。次問では添字ごとに異なる型から同時に選びます。"

/-- 選択の原理：非空型から定数関数を作る。 -/
Statement {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  Hint "関数を非空性の証人として構成します。"
  Hint (hidden := true) "入力例：`refine ⟨?_⟩`。変数名は画面に合わせてください。"
  refine ⟨?_⟩
  Hint "任意の入力 a に対する出力を作る目標にします。"
  Hint (hidden := true) "入力例：`intro a`。変数名は画面に合わせてください。"
  intro a
  Hint "非空型 β から選んだ一つの元を返します。"
  Hint (hidden := true) "入力例：`exact TextII.chooseOne h`。変数名は画面に合わせてください。"
  exact TextII.chooseOne h

NewDefinition TextII.chooseOne
NewTheorem TextII.noDescendingWithRange

Conclusion "選んだ一つの値を返す関数が作れました。新しい公理は宣言していません。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 関数を非空性の証人として構成します。 Lean：`refine ⟨?_⟩`\n2. 仮定を置くか、任意の対象を固定する。 任意の入力 a に対する出力を作る目標にします。 Lean：`intro a`\n3. 得られた証明を現在の結論に適用する。 非空型 β から選んだ一つの元を返します。 Lean：`exact TextII.chooseOne h`"
