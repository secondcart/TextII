import Game.Topics.SetOperations

World "SetOperations"
Level 18
Title "対称差が空集合であるための必要十分条件"

Introduction "
対称差が空なら、A だけに属する元も B だけに属する元もありません。順方向では `by_contra` による古典論理の背理法を使います。逆方向では、等しい集合の対称差に属するという仮定を第2回で学んだ `rcases` で二つに分け、矛盾を導きます。
"

/-- 対称差が空集合であるための必要十分条件。 -/
Statement {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
  Hint "一方だけに入る元がいなければ集合が等しいことと、等しいとき対称差が空になることを分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "対称差には一つも元がないと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "集合の等号を示すため、任意の元で A と B への所属を比較します。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "まず A から B へ、次に B から A へ所属を移します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "A に入る元を考えます。"
  Hint (hidden := true) "入力例　`intro ha`"
  intro ha
  Hint "この元が B に入らないと仮定すると、一方だけに入ることになります。"
  Hint (hidden := true) "入力例　`by_contra hnb`"
  by_contra hnb
  Hint (strict := true) "A に入り B に入らないので、対称差の左側から所属を示しておきます。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : {x} ∈ TextII.symDiffLocal {A} {B} := Or.inl ⟨{ha}, {hnb}⟩`"
  have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨ha, hnb⟩
  Hint "対称差は空という仮定を使って、いま得た所属の行き先を書き換えます。"
  Hint (hidden := true) "入力例　`rw [{h}] at {hx}`"
  rw [h] at hx
  Hint "空集合に属することは不可能です。この所属が矛盾を与えます。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx
  Hint "逆方向です。今度は B に入る元から始めます。"
  Hint (hidden := true) "入力例　`intro hb`"
  intro hb
  Hint "A に入らないと仮定すれば、B だけに属する元になります。"
  Hint (hidden := true) "入力例　`by_contra hna`"
  by_contra hna
  Hint (strict := true) "今度は対称差の右側の条件が成り立ちます。この元が対称差に入ることを記録します。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : {x} ∈ TextII.symDiffLocal {A} {B} := Or.inr ⟨{hb}, {hna}⟩`"
  have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨hb, hna⟩
  Hint "対称差が空集合という等式を、先ほど得た所属に使いましょう。"
  Hint (hidden := true) "入力例　`rw [{h}] at {hx}`"
  rw [h] at hx
  Hint "この場合も、空集合への所属そのものが矛盾になります。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx
  Hint "残る向きでは、A と B が等しいと仮定して対称差を調べます。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "B を等しい A で置き換えると、両側に同じ集合が現れます。"
  Hint (hidden := true) "入力例　`subst {B}`"
  subst B
  Hint "対称差と空集合のどちらにも元がないことを、元ごとに比べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "対称差から空集合に移す向きと、空集合を出発点とする向きを分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "同じ集合どうしの対称差に入ったと仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "対称差への所属を二つの候補に分け、最初の候補の所属と非所属を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {hx} with ⟨ha, hna⟩ | hright`"
  rcases hx with ⟨ha, hna⟩ | hright
  Hint "同じ元の所属とその否定がそろいました。否定の証明に所属の証明を渡せば矛盾します。"
  Hint (hidden := true) "入力例　`exact {hna} {ha}`"
  exact hna ha
  Hint "残った候補も、所属と非所属の組に分解しましょう。"
  Hint (hidden := true) "入力例　`rcases {hright} with ⟨hb, hnb⟩`"
  rcases hright with ⟨hb, hnb⟩
  -- 第21手と共通のヒント（変数名はゴールに合わせて表示）
  exact hnb hb
  Hint "最後は、仮に空集合に属したとします。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint "その所属だけで矛盾なので、対称差への所属も従います。"
  Hint (hidden := true) "入力例　`exact False.elim {hf}`"
  exact False.elim hf

Conclusion "
### 紙の証明
対称差が空なら、A に入る元が B に入らないと仮定すると、その元が対称差に入って矛盾します。逆の包含も同じ背理法で示し、外延性で等号を得ます。この順方向では `by_contra` を2回用い、排中律を使いました。逆向きは A = B で置き換えると、どちらの差集合への所属も同じ元についての所属と非所属を要求して矛盾します。逆向きには排中律は不要です。

### 紙で考える課題
A = {1, 2}、B = {2, 3} とします。対称差を二つの差集合の和として計算し、(A ∪ B) ∖ (A ∩ B) と一致することを確かめましょう。
"
