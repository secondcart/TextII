import Game.Levels.SetFamilies.L01_SingletonFamily
import Game.Levels.SetFamilies.L02_UnionMembership
import Game.Levels.SetFamilies.L03_InterMembership
import Game.Levels.SetFamilies.L04_UnionIntro
import Game.Levels.SetFamilies.L05_UnionElim
import Game.Levels.SetFamilies.L06_InterIntro
import Game.Levels.SetFamilies.L07_InterElim
import Game.Levels.SetFamilies.L08_SubsetUnion
import Game.Levels.SetFamilies.L09_InterSubset
import Game.Levels.SetFamilies.L10_EmptyUnion
import Game.Levels.SetFamilies.L11_EmptyInter
import Game.Levels.SetFamilies.L12_RelativeEmptyUnion
import Game.Levels.SetFamilies.L13_RelativeEmptyInter
import Game.Levels.SetFamilies.L14_Archimedean
import Game.Levels.SetFamilies.L15_PositiveIndexGt
import Game.Levels.SetFamilies.L16_IndexCastPos
import Game.Levels.SetFamilies.L17_RadiusPos
import Game.Levels.SetFamilies.L18_RadiusLt
import Game.Levels.SetFamilies.L19_CenteredOpenInter
import Game.Levels.SetFamilies.L20_PositiveOpenInter
import Game.Levels.SetFamilies.L21_ComplUnion
import Game.Levels.SetFamilies.L22_ComplInter
import Game.Levels.SetFamilies.L23_RelativeComplUnion
import Game.Levels.SetFamilies.L24_RelativeComplInter
import Game.Levels.SetFamilies.L25_ClosedUnion
import Game.Levels.SetFamilies.L26_RayInter
import Game.Levels.SetFamilies.L27_ReuseCompl

World "SetFamilies"
Title "第8回　集合族と添字"
Introduction "
共通部分を取る集合が一つもないとき、どの元が共通部分に残るでしょうか。

集合族 `A : ι → Set α` は、添字 i に集合 `A i` を対応させる関数です。第7回の「または」と「かつ」を、第4回の「ある添字で」と「すべての添字で」に広げ、添字が空の場合も同じ定義で考えます。

区間の例では、第4回第22問で導入した正の自然数の型 `TextII.PosNat` に、添字としての役割を示す別名 `TextII.PositiveIndex` を付けます。Archimedes 性を使って、大きな添字で区間がどう変わるかを調べましょう。

第11・20・26問には、クリア後に紙で考える課題があります。[第8回の解説](https://github.com/secondcart/TextII/blob/main/docs/world08.md) で「紙の課題の解答例を開く」を押すと確認できます。
"
Conclusion "
### 集合族と量化記号

和集合への所属は存在量化、共通部分への所属は全称量化です。和集合では必要な添字を一つ選び、共通部分では任意の添字に応じます。`fun i => ...` で添字に応じた新しい集合族を作れます。

### 空の添字型

添字が存在しなければ、和集合は空集合、共通部分は型全体です。基準となる集合 U がある相対的な定義では、共通部分は U になります。

### Archimedes 性

任意の実数より大きな正の自然数を選べることから、半径をいくらでも小さくできます。第19・20問では開区間の共通部分を調べ、第25・26問では大きい添字を選んで実数全体を覆うことや、共通部分が空になることを示しました。

### 排中律を使う箇所

第19問と第24問の順方向では `by_contra`、第22問の順方向では全称の否定の定理を通じて排中律を使います。第27問もこれらの定理を再利用するため古典論理に依存します。一方、第20・21・23・25・26問は排中律を使わず証明できます。

次に学べるのは第9回「冪集合と直積」です。
"
