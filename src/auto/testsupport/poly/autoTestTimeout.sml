structure autoTestTimeout :> autoTestTimeout =
struct

exception TIMEOUT = Timeout.TIMEOUT
val apply = Timeout.apply

end
