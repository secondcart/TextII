import Game.Doc.Support
import Game.Topics.SetOperations

World "SetOperations"
Level 12
Title "相対補集合のDe Morgan：和集合の否定"

Introduction "
和集合を U から除く場合の De Morgan の法則です。x ∈ U を保ちながら、選言の否定を扱います。A と B が U の部分集合であるという追加仮定は不要です。

ゴールの表示では括弧が省かれ、右辺が `U \\ A ∩ (U \\ B)` となります。差集合と共通部分は同じ優先順位で左から結合し、和集合より先に結合します。これは `(U \\ A) ∩ (U \\ B)` と同じ式です。入力するときは括弧を付けて構いません。
"

/-- 相対補集合のDe Morgan：和集合の否定。 -/
Statement {α : Type*} (U A B : Set α) : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  Hint "U の元が左右どちらに残るかを、同じ元で比べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "差集合・和集合・共通部分の条件を、それぞれ所属と否定、選言、連言に直します。"
  Hint (hidden := true) "入力例　`simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]`"
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  Hint "一度に和集合を除く条件と、別々に除いて共通部分を取る条件を互いに導きます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "U には属するが、A と B の和集合には属さないと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "U への所属は二度使います。和集合への非所属と分けておきましょう。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hu, hn⟩`"
  rcases h with ⟨hu, hn⟩
  Hint "右辺の共通部分には、二つの差集合への所属が必要です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず U への所属を使います。残るのは A への非所属です。"
  Hint (hidden := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint "もし A に入ったら何が起きるでしょうか。仮に入るとします。"
  Hint (hidden := true) "入力例　`intro ha`"
  intro ha
  Hint "A に入れば和集合の左側から入れてしまい、最初の非所属に反します。"
  Hint (hidden := true) "入力例　`exact {hn} (Or.inl {ha})`"
  exact hn (Or.inl ha)
  Hint "もう一度 U への所属を使い、今度は B に属さないことを残します。"
  Hint (hidden := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint "B に入ると仮定して矛盾を目指します。"
  Hint (hidden := true) "入力例　`intro hb`"
  intro hb
  Hint "B に入れば和集合の右側から入れるので、やはり矛盾です。"
  Hint (hidden := true) "入力例　`exact {hn} (Or.inr {hb})`"
  exact hn (Or.inr hb)
  Hint "逆向きでは、二つの差集合のどちらにも属すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "U に属する証明は重複しています。一つだけ残し、A と B の両方への非所属を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨⟨hu, hna⟩, ⟨_, hnb⟩⟩`"
  rcases h with ⟨⟨hu, hna⟩, ⟨_, hnb⟩⟩
  Hint "U への所属を先に使って、和集合に入らないことに集中します。"
  Hint (hidden := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint "和集合に入ると仮定します。A と B のどちらから入ったのでしょうか？"
  Hint (hidden := true) "入力例　`intro hab`"
  intro hab
  Hint "和集合の所属を A の場合と B の場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {hab} with ha | hb`"
  rcases hab with ha | hb
  -- 第20手と共通のヒント（変数名はゴールに合わせて表示）
  apply hna
  -- 第21手と共通のヒント（変数名はゴールに合わせて表示）
  exact ha
  Hint "この枝の所属を否定している仮定 {hnb} を使い、必要な所属を目標にします。"
  Hint (hidden := true) "入力例　`apply {hnb}`"
  apply hnb
  Hint "和集合の場合分けから得た {hb} が、いま使った非所属に反します。"
  Hint (hidden := true) "入力例　`exact {hb}`"
  exact hb

NewTheorem Set.mem_inter_iff Set.mem_union Set.mem_sdiff

Conclusion "
### 紙の証明
左辺の元は U に属し、A にも B にも属しません。よって U から A を除いた集合と U から B を除いた集合の両方に入ります。逆に右辺の二条件から U への所属が分かり、和集合に属すると仮定すれば、A の場合も B の場合も矛盾します。どちらの向きも排中律を使わずに示せます。
"
