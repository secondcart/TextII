import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 2
Title "交互に現れる0と1"

Introduction "交互に現れる0と1。\n\nこの問題の最初の方針：結論を構成する条件を個別に示す。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 交互に現れる0と1。 -/
Statement : TextII.alternatingSeq 0 = false ∧ TextII.alternatingSeq 1 = true := by
  Hint "二つの成分を確認するため連言を分解します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "0を2で割った余りは0なので false です。"
  Hint (hidden := true) "入力例：`decide`。変数名は画面に合わせてください。"
  decide
  Hint "1を2で割った余りは1なので true です。"
  Hint (hidden := true) "入力例：`decide`。変数名は画面に合わせてください。"
  decide

NewDefinition TextII.alternatingSeq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二つの成分を確認するため連言を分解します。 Lean：`constructor`\n2. 決定可能な命題を計算で確認する。 0を2で割った余りは0なので false です。 Lean：`decide`\n3. 決定可能な命題を計算で確認する。 1を2で割った余りは1なので true です。 Lean：`decide`"
