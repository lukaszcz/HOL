structure ThreadLocal :> ThreadLocal =
struct

  type 'a t = 'a Universal.tag
  val new = Universal.tag
  val get = Thread.getLocal
  val set = Thread.setLocal

  type thread = Thread.thread
  val self = Thread.self
  val equal = Thread.equal
  val isActive = Thread.isActive

end
