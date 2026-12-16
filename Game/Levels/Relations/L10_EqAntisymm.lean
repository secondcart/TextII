import Game.Topics.Relations

World "Relations"
Level 10
Title "等号の反対称性"

Introduction "RelAntisymm R は R a b と R b a の両方が成立するなら a = b となることです。対称性の否定ではありません。"

/-- 等号の反対称性。表示された命題を証明してください。 -/
Statement {α : Type*} : TextII.RelAntisymm (fun a b : α => a = b) := by
  Hint "反対称性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelAntisymm`。変数名は画面に合わせてください。"
  unfold TextII.RelAntisymm
  Hint "二つの対象と双方向の関係を仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab hba`。変数名は画面に合わせてください。"
  intro a b hab hba
  Hint "hab がそのまま a = b の証明です。すべての仮定を使う必要はありません。"
  Hint (hidden := true) "入力例：`exact hab`。変数名は画面に合わせてください。"
  exact hab

NewDefinition TextII.RelAntisymm

Conclusion "等号は対称的でも反対称的でもあります。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 反対称性の定義を展開します。 Lean：`unfold TextII.RelAntisymm`\n2. 仮定を置くか、任意の対象を固定する。 二つの対象と双方向の関係を仮定します。 Lean：`intro a b hab hba`\n3. 得られた証明を現在の結論に適用する。 hab がそのまま a = b の証明です。すべての仮定を使う必要はありません。 Lean：`exact hab`"
