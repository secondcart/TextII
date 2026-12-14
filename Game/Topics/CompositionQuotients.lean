import Game.Topics.ImagesPreimages

namespace TextII
set_option autoImplicit false

theorem compInjective {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  intro a b hab
  change g (f a) = g (f b) at hab
  have hmid : f a = f b := hg hab
  apply hf
  exact hmid

theorem compSurjective {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  intro c
  rcases hg c with ⟨b, hb⟩
  rcases hf b with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  change g (f a) = c
  rw [ha]
  exact hb

theorem compBijective {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Bijective f) (hg : Function.Bijective g) : Function.Bijective (g ∘ f) := by
  constructor
  exact TextII.compInjective f g hf.1 hg.1
  exact TextII.compSurjective f g hf.2 hg.2

theorem injectiveOfComp {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  intro a b hab
  have hcomp : (g ∘ f) a = (g ∘ f) b := congrArg g hab
  apply h
  exact hcomp

theorem surjectiveOfComp {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  intro c
  rcases h c with ⟨a, ha⟩
  refine ⟨f a, ?_⟩
  exact ha

theorem exercise16_2 {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Bijective (g ∘ f)) : Function.Injective f ∧ Function.Surjective g := by
  constructor
  exact TextII.injectiveOfComp f g h.1
  exact TextII.surjectiveOfComp f g h.2

theorem middleCompBijective : Function.Bijective (TextII.twoToOne ∘ TextII.oneToTwo) := by
  constructor
  intro a b hab
  cases a
  cases b
  rfl
  intro c
  cases c
  exact ⟨(), rfl⟩

theorem oneToTwoNotSurjective : ¬ Function.Surjective TextII.oneToTwo := by
  intro h
  rcases h true with ⟨a, ha⟩
  change false = true at ha
  cases ha

theorem twoToOneNotInjective : ¬ Function.Injective TextII.twoToOne := by
  intro h
  have heq : TextII.twoToOne false = TextII.twoToOne true := rfl
  have hbad : false = true := h heq
  cases hbad

def projection {α : Type*} (s : Setoid α) : α → Quotient s := Quotient.mk s

theorem projectionSurjective {α : Type*} (s : Setoid α) : Function.Surjective (TextII.projection s) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨a, rfl⟩

def descend {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Quotient s → β := Quotient.lift (s := s) f h

theorem descendOnRep {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl

theorem factorExist {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : f = TextII.descend s f h ∘ TextII.projection s := by
  funext a
  rfl

theorem factorUniqueness {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  funext q
  rcases TextII.projectionSurjective s q with ⟨a, ha⟩
  rw [← ha]
  change H (TextII.projection s a) = f a
  have hv : f a = H (TextII.projection s a) := congrArg (fun k : α → β => k a) hH
  exact hv.symm

theorem factorUnique {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  refine ⟨TextII.descend s f h, ?_, ?_⟩
  exact TextII.factorExist s f h
  intro H hH
  exact TextII.factorUniqueness s f h H hH

theorem descendSurjective {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective f) : Function.Surjective (TextII.descend s f h) := by
  apply TextII.surjectiveOfComp (TextII.projection s) (TextII.descend s f h)
  exact hf

abbrev Mod (d : ℤ) := Quotient (modSetoid d)

def qmod (d n : ℤ) : Mod d := projection (modSetoid d) n

theorem mod4To2Rel (a b : ℤ) (h : TextII.modRel 4 a b) : TextII.modRel 2 a b := by
  rcases h with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨2 * k, ?_⟩
  rw [hk]
  ring

theorem mod4To2Respect (a b : ℤ) (h : (TextII.modSetoid 4).r a b) : TextII.qmod 2 a = TextII.qmod 2 b := by
  apply Quotient.sound
  change TextII.modRel 2 a b
  exact TextII.mod4To2Rel a b h

def mod4To2 : Mod 4 → Mod 2 := descend (modSetoid 4) (qmod 2) mod4To2Respect

theorem mod4To2Surjective : Function.Surjective TextII.mod4To2 := by
  apply TextII.descendSurjective (TextII.modSetoid 4) (TextII.qmod 2) TextII.mod4To2Respect
  exact TextII.projectionSurjective (TextII.modSetoid 2)

theorem q4ZeroEqFour : TextII.qmod 4 0 = TextII.qmod 4 4 := by
  apply Quotient.sound
  change TextII.modRel 4 0 4
  refine ⟨-1, ?_⟩
  norm_num

theorem q3ZeroNeFour : TextII.qmod 3 0 ≠ TextII.qmod 3 4 := by
  intro heq
  have hr : TextII.modRel 3 0 4 := Quotient.exact heq
  rcases hr with ⟨k, hk⟩
  omega

theorem noMod4To3 : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  intro h
  rcases h with ⟨F, hF⟩
  apply TextII.q3ZeroNeFour
  have heq := congrArg F TextII.q4ZeroEqFour
  rw [hF 0, hF 4] at heq
  exact heq

theorem exercise16_6 {α : Type*} (s : Setoid α) : Function.Injective (TextII.projection s) ↔ ∀ a b : α, s.r a b → a = b := by
  constructor
  intro hi a b hab
  apply hi
  exact Quotient.sound hab
  intro h a b hab
  apply h a b
  exact Quotient.exact hab

def fiberSetoid {α β : Type*} (f : α → β) : Setoid α where
  r := fun a b => f a = f b
  iseqv := by
    constructor
    intro a
    rfl
    intro a b hab
    exact hab.symm
    intro a b c hab hbc
    exact hab.trans hbc

def toRange {α β : Type*} (f : α → β) (a : α) : Set.range f := ⟨f a, ⟨a, rfl⟩⟩

theorem toRangeRespect {α β : Type*} (f : α → β) (a b : α) (h : (TextII.fiberSetoid f).r a b) : TextII.toRange f a = TextII.toRange f b := by
  apply Subtype.ext
  exact h

def quotientToRange {α β : Type*} (f : α → β) : Quotient (fiberSetoid f) → Set.range f := descend (fiberSetoid f) (toRange f) (toRangeRespect f)

theorem quotientToRangeInjective {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  intro q r hqr
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩
  rw [← ha, ← hb] at hqr
  rw [← ha, ← hb]
  have heq : f a = f b := congrArg (fun y : Set.range f => y.val) hqr
  exact Quotient.sound heq

theorem quotientToRangeSurjective {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  intro y
  rcases y.property with ⟨a, ha⟩
  refine ⟨TextII.projection (TextII.fiberSetoid f) a, ?_⟩
  apply Subtype.ext
  exact ha

theorem quotientToRangeBijective {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.quotientToRangeInjective f
  exact TextII.quotientToRangeSurjective f

end TextII

/-- 代表元をその商型の元へ送る自然な射影です。 -/
DefinitionDoc TextII.projection as "TextII.projection"
/-- 代表元によらない証明を受け取り、商型からの写像を構成する定義です。 -/
DefinitionDoc Quotient.lift as "Quotient.lift"
/-- Quotient.lift により元の写像を商型上へ降ろします。h は代表元によらない証明です。 -/
DefinitionDoc TextII.descend as "TextII.descend"
/-- 法 d の合同関係による整数の商型。第11回の modSetoid を利用します。 -/
DefinitionDoc TextII.Mod as "TextII.Mod"
/-- 整数 n を法 d の同値類へ送る商写像。 -/
DefinitionDoc TextII.qmod as "TextII.qmod"
/-- 法4の合同類を法2の合同類へ送る、代表元によらない写像。 -/
DefinitionDoc TextII.mod4To2 as "TextII.mod4To2"
/-- 同じ値を取る入力を同値とする Setoid。等号の反射性・対称性・推移性を利用します。 -/
DefinitionDoc TextII.fiberSetoid as "TextII.fiberSetoid"
/-- 終域を像 Set.range f に変更した写像。値とその値が像に属する証明の組です。 -/
DefinitionDoc TextII.toRange as "TextII.toRange"
/-- 同じ値を取る入力で割った商型から、実際の像へ送る写像。 -/
DefinitionDoc TextII.quotientToRange as "TextII.quotientToRange"

/-- 出力の等号から g の単射性、次に f の単射性を利用します。 単射性を利用する順序は写像の適用順序と逆です。 -/
TheoremDoc TextII.compInjective as "TextII.compInjective"
/-- 終域から逆向きに証人を探します。 二つの全射性から必要な入力を構成できました。 -/
TheoremDoc TextII.compSurjective as "TextII.compSurjective"
/-- 既に証明した二つの命題を組み合わせます。 証明済みの定理の再利用です。 -/
TheoremDoc TextII.compBijective as "TextII.compBijective"
/-- 最初の写像で区別を失うと、合成で区別を取り戻せません。 g の単射性は仮定していません。 -/
TheoremDoc TextII.injectiveOfComp as "TextII.injectiveOfComp"
/-- 合成が到達する値は最後の写像も到達する値です。 証人の型が β であることに注意しましょう。 -/
TheoremDoc TextII.surjectiveOfComp as "TextII.surjectiveOfComp"
/-- 合成の単射性から f の単射性、全射性から g の全射性を得ます。 f の全射性と g の単射性までは保証されません。 -/
TheoremDoc TextII.exercise16_2 as "TextII.exercise16_2"
/-- 第14回の oneToTwo と twoToOne を再利用します。Unit は一元型です。 中間集合 Bool の true は合成では使われません。 -/
TheoremDoc TextII.middleCompBijective as "TextII.middleCompBijective"
/-- oneToTwo は常に false を返すため true に到達しません。 合成が全単射でも最初は全射とは限りません。 -/
TheoremDoc TextII.oneToTwoNotSurjective as "TextII.oneToTwoNotSurjective"
/-- twoToOne は false と true をともに () に送ります。 合成が全単射でも最後は単射とは限りません。 -/
TheoremDoc TextII.twoToOneNotInjective as "TextII.twoToOneNotInjective"
/-- Quotient.inductionOn は商型の元についての命題を、すべての代表元についての命題に帰着します。自然数の帰納法ではありません。 任意の商型の元には代表元が存在します。 -/
TheoremDoc TextII.projectionSurjective as "TextII.projectionSurjective"
/-- 任意の商型の元についての命題を、Quotient.mk s a の形の元について証明します。代表元を一意に選ぶ操作ではありません。 -/
TheoremDoc Quotient.inductionOn as "Quotient.inductionOn"
/-- descend は Quotient.lift を用いた学習用の定義です。 商型上の写像の値は元の写像の値と一致します。 -/
TheoremDoc TextII.descendOnRep as "TextII.descendOnRep"
/-- 可換図式 f = F ∘ projection s を、具体的な候補 F = descend s f h について確認します。 元の写像を商写像との合成で表せました。 -/
TheoremDoc TextII.factorExist as "TextII.factorExist"
/-- 別の候補 H が同じ合成を満たすと仮定します。商写像の全射性がすべての値を決めます。 商写像の全射性によって候補の値はすべて決まります。 -/
TheoremDoc TextII.factorUniqueness as "TextII.factorUniqueness"
/-- 候補、その条件、一意性の三つを与えます。 命題16.4の存在と一意性を完成させました。 -/
TheoremDoc TextII.factorUnique as "TextII.factorUnique"
/-- 元の写像が全射なら、合成の最後にある descend も全射です。 合成の定理と商写像が結び付きました。 -/
TheoremDoc TextII.descendSurjective as "TextII.descendSurjective"
/-- 差が 4k なら 2(2k) と書けます。 代表元によらないことの根拠です。 -/
TheoremDoc TextII.mod4To2Rel as "TextII.mod4To2Rel"
/-- 法4で同値な代表元の出力は法2で等しくなります。 指定された対応が代表元によらないことを証明しました。 -/
TheoremDoc TextII.mod4To2Respect as "TextII.mod4To2Respect"
/-- 整数から法2の商型への商写像は全射です。この事実を descendSurjective に渡します。 一般定理を合同類の具体例に適用しました。 -/
TheoremDoc TextII.mod4To2Surjective as "TextII.mod4To2Surjective"
/-- 法4では 0 - 4 = 4 × (-1) です。 0 と 4 は法4の同じ商型の元です。 -/
TheoremDoc TextII.q4ZeroEqFour as "TextII.q4ZeroEqFour"
/-- 法3では 0 - 4 が3の倍数ではありません。 法4と法3では代表元の同一視が異なります。 -/
TheoremDoc TextII.q3ZeroNeFour as "TextII.q3ZeroNeFour"
/-- 法4から法3への写像すべてが存在しないのではなく、同じ整数の代表元を対応させる指定の式が不可能です。 式が well-defined でないことを存在の否定として証明しました。 -/
TheoremDoc TextII.noMod4To3 as "TextII.noMod4To3"
/-- 同値な元を区別できることと、同値な元が必ず等しいことは同値です。 商写像は常に全射なので、この条件は全単射性も特徴付けます。 -/
TheoremDoc TextII.exercise16_6 as "TextII.exercise16_6"
/-- 同じ出力を取る二元から、部分型の元としての等号を証明します。 商型から像への写像を定義する条件が得られました。 -/
TheoremDoc TextII.toRangeRespect as "TextII.toRangeRespect"
/-- 商写像の全射性で二つの商型の元を代表元で表し、同じ値を取れば同値であるという定義に戻ります。 同じ値を取る入力は既に商型で同一視されています。 -/
TheoremDoc TextII.quotientToRangeInjective as "TextII.quotientToRangeInjective"
/-- 像の任意の元には、その値を与える入力が存在します。 像のすべての元に到達します。 -/
TheoremDoc TextII.quotientToRangeSurjective as "TextII.quotientToRangeSurjective"
/-- 同値関係・商型・写像・像・単射と全射を組み合わせる補充演習です。 商集合と像の自然な全単射を得ました。今後の同型定理につながります。 -/
TheoremDoc TextII.quotientToRangeBijective as "TextII.quotientToRangeBijective"
