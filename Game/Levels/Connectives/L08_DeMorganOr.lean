import Game.Topics.Connectives

World "Connectives"
Level 8
Title "De Morganの法則：選言の否定"

Introduction "
「`P` または `Q` が成り立つ」という主張を否定してみましょう。`P` が成り立つだけでも、`Q` が成り立つだけでも、もとの選言を作れてしまいます。

順方向では `¬ P` と `¬ Q` を一つずつ示します。逆方向では選言を仮定して、そのどちらの場合にも矛盾することを示します。
"

/-- De Morganの法則：選言の否定。 -/
Statement (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  Hint "少なくとも一方が真であることの否定と、両方が偽であることを結び付けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "「P または Q が成り立つ」という主張全体を否定した仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "P の否定と Q の否定を、それぞれ証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "P が真ならどんな選言が作れるでしょうか。まず P を仮定します。"
  Hint (hidden := true) "入力例　`intro hp`"
  intro hp
  Hint "元の否定と矛盾させるため、P または Q を示します。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "P が手元にあるので、選言の左から示せます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "いま仮定した P の証明を使います。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "次は Q が成り立つと仮定します。"
  Hint (hidden := true) "入力例　`intro hq`"
  intro hq
  Hint "再び最初の否定を使います。今度は Q から選言を作れます。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "Q は選言の右側にあります。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "右側を選んだ後は、仮定した Q がそのまま使えます。"
  Hint (hidden := true) "入力例　`exact {hq}`"
  exact hq
  Hint "逆に、P も Q も偽であることを出発点にします。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "二つの否定を別々に取り出し、どちらが真でも矛盾を出せるようにします。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hnp, hnq⟩`"
  rcases h with ⟨hnp, hnq⟩
  Hint "否定したい選言 P または Q を仮定します。"
  Hint (hidden := true) "入力例　`intro hpq`"
  intro hpq
  Hint "選言のどちらから証明が来たかで場合を分けます。"
  Hint (hidden := true) "入力例　`rcases {hpq} with hp | hq`"
  rcases hpq with hp | hq
  -- 第18手と共通のヒント（変数名はゴールに合わせて表示）
  apply hnp
  -- 第19手と共通のヒント（変数名はゴールに合わせて表示）
  exact hp
  Hint "この場合に対応する否定 {hnq} を使い、矛盾に必要な命題を確かめます。"
  Hint (hidden := true) "入力例　`apply {hnq}`"
  apply hnq
  Hint "場合分けで得た {hq} が、いま使った否定と衝突します。"
  Hint (hidden := true) "入力例　`exact {hq}`"
  exact hq

Conclusion "
### 証明を振り返る
`¬ (P ∨ Q)` を仮定します。`P` が成り立つと左から `P ∨ Q` を作れて矛盾します。同様に `Q` が成り立つと右から作れて矛盾します。したがって `¬ P ∧ ¬ Q` が得られます。

逆に `¬ P` と `¬ Q` がそろっていれば、`P ∨ Q` のどちらの場合にも矛盾します。ここで `rcases` が分けるのは、仮定として受け取った選言です。第7問の順方向と違い、今回はどちらの向きにも排中律は要りません。
"
