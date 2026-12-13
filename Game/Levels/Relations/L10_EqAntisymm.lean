import Game.Topics.Relations

World "Relations"
Level 10
Title "等号の反対称性"

Introduction "RelAntisymm R は R a b と R b a の両方が成立するなら a = b となることです。対称性の否定ではありません。"

/-- 等号の反対称性。表示された命題を証明してください。 -/
Statement {α : Type*} : TextII.RelAntisymm (fun a b : α => a = b) := by
  Hint "反対称性の定義を展開します。"
  unfold TextII.RelAntisymm
  Hint "二つの対象と双方向の関係を仮定します。"
  intro a b hab hba
  Hint "hab がそのまま a = b の証明です。すべての仮定を使う必要はありません。"
  exact hab

NewDefinition TextII.RelAntisymm

Conclusion "等号は対称的でも反対称的でもあります。"
