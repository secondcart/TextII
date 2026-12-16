import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 24
Title "演習9.7(1)：A × B の列挙"

Introduction "TextII.exerciseA は 1,2,3、TextII.exerciseB は 4,5 からなる有限集合です。各第一成分に対して二つの第二成分があります。"

/-- 演習9.7(1)：A × B の列挙。表示された命題を証明してください。 -/
Statement : TextII.exerciseA.product TextII.exerciseB = ({(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)} : Finset (ℕ × ℕ)) := by
  Hint "六つの順序対を列挙した有限集合と実際の直積の等号を  で確認します。"
  Hint (hidden := true) "六つの順序対を列挙した有限集合と実際の直積の等号を `decide` で確認します。"
  decide

NewDefinition TextII.exerciseA TextII.exerciseB

Conclusion "直積は六つの順序対からなる集合です。\n\n### 証明の流れとLeanの対応\n1. 決定可能な命題を計算で確認する。 Lean：`decide`"
