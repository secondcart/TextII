import Game.Topics.Connectives

World "Connectives"
Level 8
Title "De Morganの法則：選言の否定"

Introduction "
「P または Q ではない」は「P も Q も成り立たない」と同値です。順方向ではそれぞれの否定を作ります。逆方向では選言を仮定して、その各場合で矛盾を示します。
"

/-- De Morganの法則：選言の否定。 -/
Statement (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  Hint (strict := true) "少なくとも一方が真であることの否定と、両方が偽であることを結び付けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "P または Q は成り立たないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "P の否定と Q の否定を、それぞれ証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "P が真ならどんな選言が作れるでしょうか。まず P を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hp`"
  intro hp
  Hint (strict := true) "元の否定と矛盾させるため、P または Q を示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "P が手元にあるので、選言の左から示せます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "いま仮定した P の証明を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp
  Hint (strict := true) "次は Q が成り立つと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hq`"
  intro hq
  Hint (strict := true) "再び最初の否定を使います。今度は Q から選言を作れます。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "Q は選言の右側にあります。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "右側を選んだ後は、仮定した Q がそのまま使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hq}`"
  exact hq
  Hint (strict := true) "逆に、P も Q も偽であることを出発点にします。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの否定を別々に取り出し、どちらが真でも矛盾を出せるようにします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hnp, hnq⟩`"
  rcases h with ⟨hnp, hnq⟩
  Hint (strict := true) "否定したい選言 P または Q を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hpq`"
  intro hpq
  Hint (strict := true) "選言のどちらから証明が来たかで場合を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hpq} with hp | hq`"
  rcases hpq with hp | hq
  -- 第18手と共通のヒント（変数名はゴールに合わせて表示）
  apply hnp
  -- 第19手と共通のヒント（変数名はゴールに合わせて表示）
  exact hp
  Hint (strict := true) "この場合に対応する否定 {hnq} を使い、矛盾に必要な命題を確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hnq}`"
  apply hnq
  Hint (strict := true) "場合分けで得た {hq} が、いま使った否定と衝突します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hq}`"
  exact hq

Conclusion "
### 証明を振り返る
P または Q が成り立たないとします。もし P が真なら選言を作れるので矛盾し、Q についても同様です。逆に両方が偽なら、選言のどちらの枝からも矛盾が出ます。この議論に排中律は要りません。
"
