import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 25
Title "演習9.7(1)：B × A の列挙"

Introduction "先ほどとは第一成分と第二成分の役割が逆です。第一成分は 4 または 5、第二成分は 1,2,3 です。"

/-- 演習9.7(1)：B × A の列挙。表示された命題を証明してください。 -/
Statement : TextII.exerciseB.product TextII.exerciseA = ({(4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3)} : Finset (ℕ × ℕ)) := by
  Hint "決定可能な命題を計算で確認する。"
  Hint (hidden := true) "逆順の直積の列挙を `decide` で確認します。"
  decide

Conclusion "A × B と B × A はこの例では異なりますが、要素数は等しいです。\n\n### 証明の流れとLeanの対応\n1. 決定可能な命題を計算で確認する。 Lean：`decide`"
