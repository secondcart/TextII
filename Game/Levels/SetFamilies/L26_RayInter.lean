import Game.Topics.SetFamilies

World "SetFamilies"
Level 26
Title "半無限区間の共通部分は空"

Introduction "
B_n = [n,∞) の共通部分は空です。すべての n に対して n ≤ x が成り立つと仮定し、x より大きな添字を選んで矛盾を導きます。
"

/-- 半無限区間の共通部分は空。 -/
Statement : (⋂ n, TextII.rayFamily n) = (∅ : Set ℝ) := by
  Hint "どの正の整数以上でもある実数が存在するか、元を一つ固定して調べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "共通部分の条件を、すべての添字で半直線に属するという全称命題に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_iInter]`"
  rw [Set.mem_iInter]
  Hint "全半直線への所属から矛盾を得る向きと、空集合から出発する向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "仮にこの実数がすべての半直線に入っているとします。"
  Hint (hidden := true) "入力例　`intro hall`"
  intro hall
  Hint (strict := true) "その実数よりさらに大きな正の添字を取ります。これを左端にすれば外れるはずです。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.existsPositiveIndexGt {x} with ⟨n, hn⟩`"
  rcases TextII.existsPositiveIndexGt x with ⟨n, hn⟩
  Hint (strict := true) "全称の仮定をいま選んだ添字に適用しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hx := {hall} {n}`"
  have hx := hall n
  Hint "半直線への所属は、実数が左端の値以上だという不等式になります。"
  Hint (hidden := true) "入力例　`change ({n}.val : ℝ) ≤ {x} at {hx}`"
  change (n.val : ℝ) ≤ x at hx
  Hint "左端は実数より大きく選んだので、左端以上であることと矛盾します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "残る向きの仮定は空集合への所属です。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint "空集合に属するという矛盾から、必要な結論が従います。"
  Hint (hidden := true) "入力例　`exact False.elim {hf}`"
  exact False.elim hf

NewDefinition Set.Ici TextII.rayFamily

Conclusion "
### 紙の証明
すべての半直線に入る実数 x があるとすれば、すべての正の自然数 n で n ≤ x となります。Archimedes 性により x より大きい n を取れるので矛盾します。全称の仮定から直接矛盾を導くため、排中律は不要です。

### 紙で考える課題
第25問の閉区間の和集合と第26問の半直線の共通部分を比べましょう。どちらも Archimedes 性を使っていますが、添字の選び方は何が違うのでしょうか。
"
